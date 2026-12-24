/*
 * pass_external_refs.c — names that join one repository's graph to another's.
 *
 * A call into a library, or a parent class that lives in another repository,
 * has no node in this project, so it gets no CALLS / INHERITS edge. The
 * resolver still knows exactly what it is: the import says so. This pass keeps
 * that knowledge as three plain properties:
 *
 *   fqn        on a Java type or method: its declared full name
 *              (`com.acme.pay.PayService.charge`), from the `package` line
 *   ext_calls  on a Java method: the full names it calls outside this project;
 *              on a type: those its field initializers, initializer blocks and
 *              enum constants call
 *   ext_bases  on a Java type: the full names of its parents outside this
 *              project
 *
 * Another project's `fqn` equal to one of these names is the target. The
 * match is made at query time, so no edge ever crosses two projects, and
 * re-indexing one of them cannot leave a stale edge in the other.
 *
 * Where the source leaves a name open (two `import x.*`), each candidate is
 * kept: at most one of them exists, and a name nobody declares matches nothing.
 * A method inherited from a parent in another repository is recorded under that
 * parent, `com.lib.Base.getId` for a bare `getId()`; whether the project's own
 * parents declare it is only known here, on the finished graph. (An incremental
 * run does it for the files it reads again: those with an edge into a changed
 * file, so not for a grandchild of a class that changes its parent.)
 *
 * Facts are recorded per file at the unresolved-call hook (the one place every
 * resolve route, parallel, sequential and incremental, reaches with the
 * finished result) and written to the nodes in one serial pass: a worker may
 * not touch the shared buffer's nodes.
 *
 * Java only: its imports spell the full name of the target.
 */
#include "foundation/arena.h" /* FIRST: internal/cbm/arena.h shares its include guard */

#include "foundation/compat_thread.h"
#include "foundation/constants.h"
#include "foundation/hash_table.h"
#include "foundation/json_writer.h"
#include "foundation/log.h"
#include "foundation/mem_core.h"
#include "foundation/str_util.h"
#include "pipeline/pipeline_internal.h"
#include "pipeline/lsp_resolve.h"
#include "graph_buffer/graph_buffer.h"
#include "discover/discover.h"
#include "cbm.h"
#include "helpers.h" /* cbm_fqn_module_source_lang */
#include "yyjson/yyjson.h"

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ER_INITIAL_ROWS = 256,
    ER_GROWTH = 2,
    ER_LOG_BUF = 32,
    ER_ESCAPE_FACTOR = 6, /* worst case: one byte becomes \u00XX */
    ER_MAX_ANCESTORS = 64,
};

/* The order is the order of the keys in properties_json. ER_INHERITED is no
 * key: er_expand_inherited turns it into ER_CALL rows. Its value is a project
 * type, ER_SEP and either the method it may inherit, or the full name to use
 * when neither it nor its parents in the project have that method. */
typedef enum { ER_FQN = 0, ER_BASE = 1, ER_CALL = 2, ER_KINDS = 3, ER_INHERITED = 3 } er_kind_t;
#define ER_SEP '\n'

static const char *const k_er_keys[ER_KINDS] = {"fqn", "ext_bases", "ext_calls"};

typedef struct {
    const char *qn;    /* node the fact belongs to */
    const char *file;  /* file it was read from */
    const char *value; /* full Java name */
    er_kind_t kind;
} er_row_t;

typedef struct {
    CBMArena arena;
    er_row_t *rows;
    int count;
    int capacity;
    bool failed;
} er_rows_t;

struct cbm_ext_refs {
    cbm_mutex_t mutex; /* one append per file, after its resolution */
    er_rows_t all;
};

/* ── Rows ───────────────────────────────────────────────────────── */

static void er_rows_init(er_rows_t *r) {
    memset(r, 0, sizeof(*r));
    cbm_arena_init(&r->arena);
}

static void er_rows_free(er_rows_t *r) {
    cbm_free(CBM_MEM_CLASS_RESOLVE, r->rows);
    cbm_arena_destroy(&r->arena);
    memset(r, 0, sizeof(*r));
}

/* Strings are borrowed: they must live as long as r. */
static void er_rows_push(er_rows_t *r, er_row_t row) {
    if (r->failed || !row.qn || !row.file || !row.value) {
        r->failed = true;
        return;
    }
    if (r->count == r->capacity) {
        int capacity = r->capacity ? r->capacity * ER_GROWTH : ER_INITIAL_ROWS;
        er_row_t *rows =
            cbm_realloc(CBM_MEM_CLASS_RESOLVE, r->rows, (size_t)capacity * sizeof(*rows));
        if (!rows) {
            r->failed = true;
            return;
        }
        r->rows = rows;
        r->capacity = capacity;
    }
    r->rows[r->count++] = row;
}

static int er_row_cmp(const void *a, const void *b) {
    const er_row_t *x = a;
    const er_row_t *y = b;
    int c = strcmp(x->qn, y->qn);
    if (c == 0) {
        c = strcmp(x->file, y->file);
    }
    if (c == 0) {
        c = (int)x->kind - (int)y->kind;
    }
    return c != 0 ? c : strcmp(x->value, y->value);
}

/* Sorted by node, file, kind, value, without repeats: the result does not
 * depend on which worker finished first. */
static void er_rows_sort(er_rows_t *r) {
    if (r->count < 2) {
        return;
    }
    qsort(r->rows, (size_t)r->count, sizeof(*r->rows), er_row_cmp);
    int w = 1;
    for (int i = 1; i < r->count; i++) {
        if (er_row_cmp(&r->rows[w - 1], &r->rows[i]) != 0) {
            r->rows[w++] = r->rows[i];
        }
    }
    r->count = w;
}

/* ── Java names ─────────────────────────────────────────────────── */

static bool er_has_prefix(const char *s, const char *prefix) {
    return strncmp(s, prefix, strlen(prefix)) == 0;
}

/* The JDK is in no indexed repository, and most outside calls go there. */
static bool er_is_jdk(const char *name) {
    return er_has_prefix(name, "java.") || er_has_prefix(name, "javax.");
}

/* `com.acme.Type...`: a package, then a type. */
static bool er_is_java_full_name(const char *name) {
    if (!name || !islower((unsigned char)name[0])) {
        return false;
    }
    for (const char *p = name; (p = strchr(p, '.')) != NULL; p++) {
        if (isupper((unsigned char)p[1])) {
            return true;
        }
    }
    return false;
}

/* ── Recording one file ─────────────────────────────────────────── */

typedef struct {
    er_rows_t *out;
    const char *file;
    const CBMFileResult *result;
} er_file_t;

static void er_add(const er_file_t *f, const char *qn, er_kind_t kind, const char *value) {
    er_rows_push(f->out, (er_row_t){.qn = qn, .file = f->file, .value = value, .kind = kind});
}

static bool er_def_is_named(const CBMDefinition *def) {
    return def->qualified_name && def->label &&
           (cbm_label_is_type_like(def->label) || strcmp(def->label, "Method") == 0 ||
            strcmp(def->label, "Function") == 0);
}

/* The declared full name: the QN with its directory part replaced by the
 * package (Java QNs are <project>.<directory>.<Type>[.<member>]). */
static void er_record_fqn(const er_file_t *f, const CBMDefinition *def, const char *module_qn) {
    size_t n = strlen(module_qn);
    const char *qn = def->qualified_name;
    if (strncmp(qn, module_qn, n) != 0 || qn[n] != '.') {
        return;
    }
    const char *rest = qn + n + 1;
    int len = def->qn_sig_off > n + 1 ? (int)(def->qn_sig_off - n - 1) : (int)strlen(rest);
    const char *package = f->result->namespace_name;
    er_add(f, qn, ER_FQN,
           package && package[0] ? cbm_arena_sprintf(&f->out->arena, "%s.%.*s", package, len, rest)
                                 : cbm_arena_sprintf(&f->out->arena, "%.*s", len, rest));
}

static void er_record_base(const er_file_t *f, const char *qn, const char *full_name) {
    if (!full_name) {
        f->out->failed = true;
    } else if (er_is_java_full_name(full_name) && !er_is_jdk(full_name)) {
        er_add(f, qn, ER_BASE, full_name);
    }
}

/* One name of an `extends` / `implements` clause, as the source spells it.
 * An import that names the type decides. Without one the type is in the same
 * package or in an `import x.*` package; the file alone cannot say which, so
 * each is kept: at most one of them exists, or javac would refuse the file. */
static void er_record_bases_of_name(const er_file_t *f, const char *qn, const char *spelled) {
    CBMArena *a = &f->out->arena;
    size_t len = strcspn(spelled, "<[ \t\r\n");
    if (len == 0) {
        return;
    }
    const char *name = cbm_arena_strndup(a, spelled, len);
    if (!name || islower((unsigned char)name[0])) {
        er_record_base(f, qn, name); /* already a full name */
        return;
    }
    /* `Outer.Inner`: the import names Outer. */
    size_t head = strcspn(name, ".");
    const CBMImportArray *imports = &f->result->imports;
    for (int i = 0; i < imports->count; i++) {
        const CBMImport *imp = &imports->items[i];
        if (imp->local_name && imp->module_path && strncmp(imp->local_name, name, head) == 0 &&
            imp->local_name[head] == '\0') {
            er_record_base(f, qn, cbm_arena_sprintf(a, "%s%s", imp->module_path, name + head));
            return;
        }
    }
    const char *package = f->result->namespace_name;
    if (package && package[0]) {
        er_record_base(f, qn, cbm_arena_sprintf(a, "%s.%s", package, name));
    }
    for (int i = 0; i < imports->count; i++) {
        const char *path = imports->items[i].module_path;
        if (path && islower((unsigned char)path[0]) && !er_is_java_full_name(path)) {
            er_record_base(f, qn, cbm_arena_sprintf(a, "%s.%s", path, name));
        }
    }
}

/* Only `lsp_external` and the name-only rows (cbm.h): the resolver knew every
 * type of the project and this one is not among them. Its unresolved rows also
 * come from the per-file run, which knows one file, and mostly name the
 * project's own types (a getter Lombok generates). */
static void er_record_calls(const er_file_t *f) {
    const CBMResolvedCallArray *calls = &f->result->resolved_calls;
    for (int i = 0; i < calls->count; i++) {
        const CBMResolvedCall *rc = &calls->items[i];
        bool name_only = rc->kind == CBM_RESOLVED_NAME_ONLY;
        if (!rc->caller_qn || !rc->callee_qn || !rc->strategy) {
            continue;
        }
        if (name_only && strcmp(rc->strategy, CBM_JAVA_NAME_INHERITED) == 0) {
            const char *dot = strrchr(rc->callee_qn, '.');
            if (dot) {
                er_add(f, rc->caller_qn, ER_INHERITED,
                       cbm_arena_sprintf(&f->out->arena, "%.*s%c%s", (int)(dot - rc->callee_qn),
                                         rc->callee_qn, ER_SEP, dot + 1));
            }
        } else if ((name_only || cbm_pipeline_java_external_target(CBM_LANG_JAVA, rc)) &&
                   !er_is_jdk(rc->callee_qn) && er_is_java_full_name(rc->callee_qn)) {
            bool certain = !name_only || !rc->reason;
            er_add(f, rc->caller_qn, certain ? ER_CALL : ER_INHERITED,
                   certain ? rc->callee_qn
                           : cbm_arena_sprintf(&f->out->arena, "%s%c%s", rc->reason, ER_SEP,
                                               rc->callee_qn));
        }
    }
}

cbm_ext_refs_t *cbm_ext_refs_new(void) {
    cbm_ext_refs_t *r = cbm_alloc(CBM_MEM_CLASS_RESOLVE, sizeof(*r));
    if (r) {
        er_rows_init(&r->all);
        cbm_mutex_init(&r->mutex);
    }
    return r;
}

void cbm_ext_refs_free(cbm_ext_refs_t *r) {
    if (r) {
        er_rows_free(&r->all);
        cbm_mutex_destroy(&r->mutex);
        cbm_free(CBM_MEM_CLASS_RESOLVE, r);
    }
}

void cbm_ext_refs_record(cbm_ext_refs_t *r, const char *project, const char *rel_path,
                         const CBMFileResult *result) {
    if (!r || !project || !rel_path || !result) {
        return;
    }
    const char *slash = strrchr(rel_path, '/');
    if (cbm_language_for_filename(slash ? slash + 1 : rel_path) != CBM_LANG_JAVA) {
        return;
    }
    er_rows_t rows;
    er_rows_init(&rows);
    er_file_t f = {.out = &rows, .file = rel_path, .result = result};
    const char *module_qn =
        cbm_fqn_module_source_lang(&rows.arena, project, rel_path, CBM_LANG_JAVA);
    if (!module_qn) {
        rows.failed = true;
    }
    for (int i = 0; module_qn && i < result->defs.count; i++) {
        const CBMDefinition *def = &result->defs.items[i];
        if (!er_def_is_named(def)) {
            continue;
        }
        er_record_fqn(&f, def, module_qn);
        for (int b = 0; def->base_classes && def->base_classes[b]; b++) {
            er_record_bases_of_name(&f, def->qualified_name, def->base_classes[b]);
        }
    }
    er_record_calls(&f);
    er_rows_sort(&rows);

    cbm_mutex_lock(&r->mutex);
    er_rows_t *all = &r->all;
    all->failed = all->failed || rows.failed;
    const char *file = cbm_arena_strdup(&all->arena, rel_path);
    const char *qn = NULL;
    for (int i = 0; i < rows.count && !all->failed; i++) {
        const er_row_t *row = &rows.rows[i];
        /* Sorted by node: its rows share one copy of the QN. */
        if (!qn || strcmp(qn, row->qn) != 0) {
            qn = cbm_arena_strdup(&all->arena, row->qn);
        }
        er_rows_push(all, (er_row_t){.qn = qn,
                                     .file = file,
                                     .value = cbm_arena_strdup(&all->arena, row->value),
                                     .kind = row->kind});
    }
    cbm_mutex_unlock(&r->mutex);
    er_rows_free(&rows);
}

/* ── Writing the nodes ──────────────────────────────────────────── */

/* True when target, a parent this project does have, is the type full_name. */
static bool er_node_is(const cbm_gbuf_node_t *target, const char *full_name,
                       const CBMHashTable *fqns) {
    const char *known = cbm_ht_get(fqns, target->qualified_name);
    if (known) {
        return strcmp(known, full_name) == 0;
    }
    /* Not read in this run (incremental): the directories spell the package. */
    size_t q = strlen(target->qualified_name);
    size_t n = strlen(full_name);
    return q > n && target->qualified_name[q - n - 1] == '.' &&
           strcmp(target->qualified_name + q - n, full_name) == 0;
}

static bool er_base_is_inside(const cbm_gbuf_t *gb, const cbm_gbuf_node_t *node,
                              const char *full_name, const CBMHashTable *fqns) {
    static const char *const types[] = {"INHERITS", "IMPLEMENTS"};
    for (size_t t = 0; t < sizeof(types) / sizeof(types[0]); t++) {
        const cbm_gbuf_edge_t **edges = NULL;
        int count = 0;
        if (cbm_gbuf_find_edges_by_source_type(gb, node->id, types[t], &edges, &count) != 0) {
            continue;
        }
        for (int i = 0; i < count; i++) {
            const cbm_gbuf_node_t *target = cbm_gbuf_find_by_id(gb, edges[i]->target_id);
            if (target && target->qualified_name && er_node_is(target, full_name, fqns)) {
                return true;
            }
        }
    }
    return false;
}

/* rows[at], a parent of node, is one this project declares: it, or another
 * guess at the same spelled name (er_record_bases_of_name keeps one per
 * package the file could mean) has its INHERITS / IMPLEMENTS edge. */
static bool er_base_is_resolved(const cbm_gbuf_t *gb, const cbm_gbuf_node_t *node,
                                const er_row_t *rows, int count, int at, const CBMHashTable *fqns) {
    const char *name = strrchr(rows[at].value, '.');
    for (int i = 0; i < count; i++) {
        const char *other = rows[i].kind == ER_BASE ? strrchr(rows[i].value, '.') : NULL;
        if (other && name && strcmp(other, name) == 0 &&
            er_base_is_inside(gb, node, rows[i].value, fqns)) {
            return true;
        }
    }
    return false;
}

static bool er_has_keys(const char *json) {
    for (int k = 0; k < ER_KINDS; k++) {
        char key[CBM_SZ_32];
        (void)snprintf(key, sizeof(key), "\"%s\":", k_er_keys[k]);
        if (strstr(json, key)) {
            return true;
        }
    }
    return false;
}

static void *er_json_alloc(void *ctx, size_t size) {
    (void)ctx;
    return cbm_alloc(CBM_MEM_CLASS_RESOLVE, size);
}

static void *er_json_realloc(void *ctx, void *ptr, size_t old_size, size_t size) {
    (void)ctx;
    (void)old_size;
    return cbm_realloc(CBM_MEM_CLASS_RESOLVE, ptr, size);
}

static void er_json_free(void *ctx, void *ptr) {
    (void)ctx;
    cbm_free(CBM_MEM_CLASS_RESOLVE, ptr);
}

/* json without the three keys: a node re-resolved from a loaded graph still
 * carries the previous run's. The caller frees the string (class RESOLVE);
 * NULL on failure. */
static char *er_strip_keys(const char *json) {
    const yyjson_alc alc = {
        .malloc = er_json_alloc, .realloc = er_json_realloc, .free = er_json_free};
    /* yyjson_read_opts reads the text only (no in-situ flag). */
    yyjson_doc *doc =
        yyjson_read_opts((char *)json, strlen(json), YYJSON_READ_NUMBER_AS_RAW, &alc, NULL);
    yyjson_mut_doc *mut = doc ? yyjson_doc_mut_copy(doc, &alc) : NULL;
    yyjson_mut_val *root = mut ? yyjson_mut_doc_get_root(mut) : NULL;
    char *out = NULL;
    if (yyjson_mut_is_obj(root)) {
        for (int k = 0; k < ER_KINDS; k++) {
            (void)yyjson_mut_obj_remove_key(root, k_er_keys[k]);
        }
        out = cbm_json_write_text(mut, &alc, NULL);
    }
    yyjson_mut_doc_free(mut);
    yyjson_doc_free(doc);
    return out;
}

static char *er_put_string(char *w, const char *end, const char *s) {
    *w++ = '"';
    int n = cbm_json_escape(w, (int)(end - w), s);
    w += n > 0 ? n : 0;
    *w++ = '"';
    return w;
}

/* Append rows (one node's, sorted by kind) to the node's properties. */
static bool er_write_node(cbm_gbuf_node_t *node, const er_row_t *rows, int count) {
    const char *old = node->properties_json ? node->properties_json : "{}";
    char *stripped = NULL;
    if (er_has_keys(old)) {
        stripped = er_strip_keys(old);
        if (!stripped) {
            return false;
        }
        old = stripped;
    }
    size_t olen = strlen(old);
    size_t size = olen + CBM_SZ_64;
    for (int i = 0; i < count; i++) {
        size += (strlen(rows[i].value) * ER_ESCAPE_FACTOR) + CBM_SZ_32;
    }
    char *json = olen >= 2 && old[olen - 1] == '}' ? cbm_alloc(CBM_MEM_CLASS_RESOLVE, size) : NULL;
    if (!json) {
        cbm_free(CBM_MEM_CLASS_RESOLVE, stripped);
        return false;
    }
    const char *end = json + size;
    memcpy(json, old, olen - 1); /* without the closing brace */
    char *w = json + olen - 1;
    for (int i = 0; i < count; i++) {
        er_kind_t kind = rows[i].kind;
        bool opens = i == 0 || rows[i - 1].kind != kind;
        bool closes = i + 1 == count || rows[i + 1].kind != kind;
        if (kind == ER_FQN && !opens) {
            continue; /* one name per node */
        }
        if (i > 0 || olen > 2) {
            *w++ = ',';
        }
        if (opens) {
            w = er_put_string(w, end, k_er_keys[kind]);
            *w++ = ':';
            if (kind != ER_FQN) {
                *w++ = '[';
            }
        }
        w = er_put_string(w, end, rows[i].value);
        if (closes && kind != ER_FQN) {
            *w++ = ']';
        }
    }
    *w++ = '}';
    *w = '\0';
    bool ok = cbm_gbuf_node_set_properties_json(node, json) == 0;
    cbm_free(CBM_MEM_CLASS_RESOLVE, json);
    cbm_free(CBM_MEM_CLASS_RESOLVE, stripped);
    return ok;
}

/* ── Inherited methods ──────────────────────────────────────────── */

typedef struct {
    er_rows_t *all; /* sorted by node, file, kind */
    const cbm_gbuf_t *gb;
    cbm_store_t *stored;        /* what gb leaves out of the files not read in this run
                                 * (NULL: nothing), under the same node ids */
    const CBMHashTable *fqns;   /* node QN -> fqn, of the files read in this run */
    const CBMHashTable *groups; /* node QN -> its first row in all, from 1 */
} er_graph_t;

/* The targets of node's edges of one type, in the arena. */
static int er_targets(const er_graph_t *g, const cbm_gbuf_node_t *node, const char *type,
                      const cbm_gbuf_node_t ***out) {
    const cbm_gbuf_edge_t **edges = NULL;
    cbm_edge_t *stored = NULL;
    int count = 0;
    int stored_count = 0;
    if (cbm_gbuf_find_edges_by_source_type(g->gb, node->id, type, &edges, &count) != 0) {
        count = 0;
    }
    if (g->stored && cbm_store_find_edges_by_source_type(g->stored, node->id, type, &stored,
                                                         &stored_count) != CBM_STORE_OK) {
        stored_count = 0;
    }
    *out = cbm_arena_alloc(&g->all->arena, (size_t)(count + stored_count + 1) * sizeof(**out));
    g->all->failed = g->all->failed || !*out;
    int n = 0;
    for (int i = 0; *out && i < count + stored_count; i++) {
        const cbm_gbuf_node_t *target = cbm_gbuf_find_by_id(
            g->gb, i < count ? edges[i]->target_id : stored[i - count].target_id);
        if (target) {
            (*out)[n++] = target;
        }
    }
    cbm_store_free_edges(stored, stored_count);
    return n;
}

/* The properties of a node whose file was not read in this run. */
static const char *er_old_properties(const er_graph_t *g, const cbm_gbuf_node_t *node) {
    cbm_node_t row = {0};
    if (!g->stored || cbm_store_find_node_by_id(g->stored, node->id, &row) != CBM_STORE_OK) {
        return node->properties_json ? node->properties_json : "";
    }
    const char *props =
        cbm_arena_strdup(&g->all->arena, row.properties_json ? row.properties_json : "");
    cbm_node_free_fields(&row);
    return props ? props : "";
}

/* The full name a type declares, "" when it has none. */
static const char *er_fqn_of(const er_graph_t *g, const cbm_gbuf_node_t *node) {
    static const char key[] = "\"fqn\":\"";
    const char *known = cbm_ht_get(g->fqns, node->qualified_name);
    const char *at = known ? NULL : strstr(er_old_properties(g, node), key);
    if (at) {
        at += sizeof(key) - 1;
        known = cbm_arena_strndup(&g->all->arena, at, strcspn(at, "\""));
    }
    return known ? known : "";
}

/* full is the resolver's name of the type fqn: the same, or without the outer
 * types, which it leaves out (`com.acme.Builder` for com.acme.Order.Builder). */
static bool er_names_type(const char *full, const char *fqn) {
    const char *name = strrchr(full, '.');
    const char *last = strrchr(fqn, '.');
    return strcmp(full, fqn) == 0 || (name && last && strcmp(name, last) == 0 &&
                                      strncmp(full, fqn, (size_t)(name + 1 - full)) == 0);
}

static int er_add_node(const cbm_gbuf_node_t **set, int count, const cbm_gbuf_node_t *node) {
    for (int i = 0; i < count; i++) {
        if (set[i] == node) {
            return count;
        }
    }
    if (node && count < ER_MAX_ANCESTORS) {
        set[count++] = node;
    }
    return count;
}

/* The project types `type` (a node QN or a full Java name) stands for. */
static int er_find_types(const er_graph_t *g, const char *type, const cbm_gbuf_node_t **out) {
    int count = er_add_node(out, 0, cbm_gbuf_find_by_qn(g->gb, type));
    const char *name = strrchr(type, '.');
    const cbm_gbuf_node_t **same = NULL;
    int same_count = 0;
    if (count > 0 || !name || cbm_gbuf_find_by_name(g->gb, name + 1, &same, &same_count) != 0) {
        return count;
    }
    for (int i = 0; i < same_count; i++) {
        if (cbm_label_is_type_like(same[i]->label) && er_names_type(type, er_fqn_of(g, same[i]))) {
            count = er_add_node(out, count, same[i]);
        }
    }
    return count;
}

static bool er_declares(const er_graph_t *g, const cbm_gbuf_node_t *type, const char *method) {
    const cbm_gbuf_node_t **methods = NULL;
    int count = er_targets(g, type, "DEFINES_METHOD", &methods);
    for (int i = 0; i < count; i++) {
        if (methods[i]->name && strcmp(methods[i]->name, method) == 0) {
            return true;
        }
    }
    return false;
}

static int er_add_parents(const er_graph_t *g, const cbm_gbuf_node_t *type,
                          const cbm_gbuf_node_t **set, int count) {
    static const char *const kinds[] = {"INHERITS", "IMPLEMENTS"};
    for (size_t k = 0; k < sizeof(kinds) / sizeof(kinds[0]); k++) {
        const cbm_gbuf_node_t **parents = NULL;
        int n = er_targets(g, type, kinds[k], &parents);
        for (int i = 0; i < n; i++) {
            count = er_add_node(set, count, parents[i]);
        }
    }
    return count;
}

static void er_add_call(const er_graph_t *g, const char *qn, const char *file, const char *type,
                        const char *method) {
    er_rows_push(g->all,
                 (er_row_t){.qn = qn,
                            .file = file,
                            .value = cbm_arena_sprintf(&g->all->arena, "%s.%s", type, method),
                            .kind = ER_CALL});
}

/* `<base>.<method>` for each parent of type that is outside the project: from
 * this run's rows, or from the old node when its file was not read again. */
static void er_add_base_calls(const er_graph_t *g, const cbm_gbuf_node_t *type, const char *qn,
                              const char *file, const char *method) {
    size_t at = (size_t)(uintptr_t)cbm_ht_get(g->groups, type->qualified_name);
    if (at > 0) {
        int first = (int)at - 1;
        int count = 0;
        while (first + count < g->all->count &&
               strcmp(g->all->rows[first + count].qn, type->qualified_name) == 0) {
            count++;
        }
        for (int i = 0; i < count; i++) {
            const er_row_t *row = &g->all->rows[first + i];
            if (row->kind == ER_BASE &&
                !er_base_is_resolved(g->gb, type, &g->all->rows[first], count, i, g->fqns)) {
                er_add_call(g, qn, file, row->value, method);
            }
        }
        return;
    }
    static const char key[] = "\"ext_bases\":[";
    const char *list = strstr(er_old_properties(g, type), key);
    if (!list) {
        return;
    }
    /* Java names: no quote or bracket inside, nothing to unescape. */
    for (const char *p = list + sizeof(key) - 1; *p == '"' || *p == ',';) {
        p += *p == ',' ? 1 : 0;
        size_t len = *p == '"' ? strcspn(p + 1, "\"") : 0;
        if (len == 0) {
            return;
        }
        er_add_call(g, qn, file, cbm_arena_strndup(&g->all->arena, p + 1, len), method);
        p += len + 2;
    }
}

/* Turn each ER_INHERITED row into the ER_CALL rows it stands for: none when the
 * type or one of its parents in the project declares the method. */
static void er_expand_inherited(const er_graph_t *g) {
    er_rows_t *all = g->all;
    int count = all->count;
    for (int i = 0; i < count && !all->failed; i++) {
        er_row_t row = all->rows[i]; /* a push may move the rows */
        const char *sep = row.kind == ER_INHERITED ? strchr(row.value, ER_SEP) : NULL;
        char *type =
            sep ? cbm_arena_strndup(&all->arena, row.value, (size_t)(sep - row.value)) : NULL;
        if (!type) {
            all->failed = all->failed || sep;
            continue;
        }
        const char *last = strrchr(sep + 1, '.');
        const char *method = last ? last + 1 : sep + 1;
        const cbm_gbuf_node_t *types[ER_MAX_ANCESTORS];
        int n = er_find_types(g, type, types);
        bool inside = false;
        for (int t = 0; t < n && !inside; t++) {
            inside = er_declares(g, types[t], method);
            n = er_add_parents(g, types[t], types, n);
        }
        if (last && !inside) {
            row.kind = ER_CALL;
            row.value = sep + 1;
            er_rows_push(all, row);
        }
        for (int t = 0; t < n && !inside && !last; t++) {
            er_add_base_calls(g, types[t], row.qn, row.file, method);
        }
    }
    int w = 0;
    for (int i = 0; i < all->count; i++) {
        if (all->rows[i].kind != ER_INHERITED) {
            all->rows[w++] = all->rows[i];
        }
    }
    all->count = w;
    er_rows_sort(all);
}

int cbm_ext_refs_apply(cbm_ext_refs_t *r, cbm_gbuf_t *gb, cbm_store_t *stored) {
    if (!r || !gb) {
        return 0;
    }
    er_rows_t *all = &r->all;
    if (all->failed) {
        return CBM_NOT_FOUND;
    }
    if (all->count == 0) {
        return 0;
    }
    er_rows_sort(all);
    CBMHashTable *fqns = cbm_ht_create_in(CBM_MEM_CLASS_RESOLVE, 0);
    CBMHashTable *groups = cbm_ht_create_in(CBM_MEM_CLASS_RESOLVE, 0);
    all->failed = !fqns || !groups;
    for (int i = 0; i < all->count && !all->failed; i++) {
        if (all->rows[i].kind == ER_FQN) {
            (void)cbm_ht_set(fqns, all->rows[i].qn, (void *)all->rows[i].value);
        }
        if (i == 0 || strcmp(all->rows[i - 1].qn, all->rows[i].qn) != 0) {
            (void)cbm_ht_set(groups, all->rows[i].qn, (void *)(uintptr_t)(i + 1));
        }
    }
    if (!all->failed) {
        er_expand_inherited(
            &(er_graph_t){.all = all, .gb = gb, .stored = stored, .fqns = fqns, .groups = groups});
    }
    cbm_ht_free(groups);
    er_row_t *keep = cbm_alloc(CBM_MEM_CLASS_RESOLVE, (size_t)(all->count + 1) * sizeof(*keep));
    all->failed = all->failed || !keep;
    int written = 0;
    for (int i = 0; i < all->count && !all->failed;) {
        const er_row_t *first = &all->rows[i];
        int group = 1;
        while (i + group < all->count && strcmp(first[group].qn, first->qn) == 0 &&
               strcmp(first[group].file, first->file) == 0) {
            group++;
        }
        i += group;
        cbm_gbuf_node_t *node = (cbm_gbuf_node_t *)cbm_gbuf_find_by_qn(gb, first->qn);
        /* Two files may spell one QN; the node belongs to one of them. */
        bool mine = node && node->file_path && strcmp(node->file_path, first->file) == 0;
        int n = 0;
        for (int k = 0; mine && k < group; k++) {
            if (first[k].kind != ER_BASE || !er_base_is_resolved(gb, node, first, group, k, fqns)) {
                keep[n++] = first[k];
            }
        }
        if (n > 0) {
            all->failed = !er_write_node(node, keep, n);
            written++;
        }
    }
    cbm_free(CBM_MEM_CLASS_RESOLVE, keep);
    cbm_ht_free(fqns);
    return all->failed ? CBM_NOT_FOUND : written;
}

void cbm_pipeline_pass_external_refs(cbm_pipeline_ctx_t *ctx) {
    int written =
        cbm_ext_refs_apply(cbm_pipeline_ext_refs(ctx->pipeline), ctx->gbuf, ctx->stored_graph);
    if (written < 0) {
        cbm_log_warn("pass.external_refs", "status", "incomplete", "reason", "out_of_memory");
        return;
    }
    char n[ER_LOG_BUF];
    (void)snprintf(n, sizeof(n), "%d", written);
    cbm_log_info("pass.done", "pass", "external_refs", "nodes", n);
}
