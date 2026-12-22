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
 *   ext_calls  on a Java method: the full names it calls outside this project
 *   ext_bases  on a Java type: the full names of its parents outside this
 *              project
 *
 * Another project's `fqn` equal to one of these names is the target. The
 * match is made at query time, so no edge ever crosses two projects, and
 * re-indexing one of them cannot leave a stale edge in the other.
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
};

/* The order is the order of the keys in properties_json. */
typedef enum { ER_FQN = 0, ER_BASE = 1, ER_CALL = 2, ER_KINDS = 3 } er_kind_t;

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

/* Only `lsp_external` rows: the resolver knew every type of the project and
 * this one is not among them. Its other unresolved rows also come from the
 * per-file run, which knows one file, and mostly name the project's own types
 * (a getter Lombok generates). */
static void er_record_calls(const er_file_t *f) {
    const CBMResolvedCallArray *calls = &f->result->resolved_calls;
    for (int i = 0; i < calls->count; i++) {
        const CBMResolvedCall *rc = &calls->items[i];
        if (rc->caller_qn && cbm_pipeline_java_external_target(CBM_LANG_JAVA, rc) &&
            !er_is_jdk(rc->callee_qn) && er_is_java_full_name(rc->callee_qn)) {
            er_add(f, rc->caller_qn, ER_CALL, rc->callee_qn);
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

int cbm_ext_refs_apply(cbm_ext_refs_t *r, cbm_gbuf_t *gb) {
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
    er_row_t *keep = cbm_alloc(CBM_MEM_CLASS_RESOLVE, (size_t)all->count * sizeof(*keep));
    all->failed = !fqns || !keep;
    for (int i = 0; i < all->count && !all->failed; i++) {
        if (all->rows[i].kind == ER_FQN) {
            (void)cbm_ht_set(fqns, all->rows[i].qn, (void *)all->rows[i].value);
        }
    }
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
    int written = cbm_ext_refs_apply(cbm_pipeline_ext_refs(ctx->pipeline), ctx->gbuf);
    if (written < 0) {
        cbm_log_warn("pass.external_refs", "status", "incomplete", "reason", "out_of_memory");
        return;
    }
    char n[ER_LOG_BUF];
    (void)snprintf(n, sizeof(n), "%d", written);
    cbm_log_info("pass.done", "pass", "external_refs", "nodes", n);
}
