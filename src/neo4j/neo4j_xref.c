/*
 * neo4j_xref.c — The uses of a Java type, method or constant across projects.
 *
 * No edge crosses two projects: a caller only keeps the full name of what it
 * calls (`ext_calls`), reads or names (`ext_uses`), and a type that of its
 * parents (`ext_bases`). One lookup in the fulltext index finds the direct uses.
 * A member is also used through the subtypes (`invoice.getId()` for Base.getId),
 * and those may live in other projects again, so the subtypes are collected
 * first, level by level.
 *
 * For a.getB().getC() the caller knows A, not what getB() returns: it keeps the
 * chain, `getC()@com.lib.A#getB()` (`ext_chains`). The chains that end in the
 * member asked for are followed here, a step at a time for all of them, along
 * the declared types of the steps (`type_fqn`), to see which end at its type.
 */
#include "neo4j/neo4j_xref.h"

#include "foundation/hash_table.h"
#include "neo4j/neo4j_store.h"
#include "neo4j/neo4j_sync.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    XREF_MAX_LEVELS = 8,
    XREF_MAX_NAMES = 5000,
    XREF_MAX_STEPS = 50000, /* distinct steps of the chains one question follows */
    XREF_STEP_BATCH = 2000, /* looked up in one query */
    XREF_COL_VIA = 4,
    XREF_COL_NAME = 5, /* sixth column of the internal queries */
};
#define XREF_CONTAINER '[' /* a type_fqn: a JDK container of the type */
#define XREF_STEP '#'
#define XREF_MEMBER_END '@' /* a chain: its last member, this, its first type */

/* ── Names ──────────────────────────────────────────────────────── */

bool cbm_neo4j_xref_is_full_name(const char *name) {
    if (!name || !islower((unsigned char)name[0])) {
        return false;
    }
    bool type = false;
    for (const char *p = name; *p; p++) {
        if (!isalnum((unsigned char)*p) && *p != '_' && *p != '$' && *p != '.') {
            return false;
        }
        type = type || (*p == '.' && isupper((unsigned char)p[1]));
    }
    return type;
}

typedef struct {
    char **items;
    int count;
    int capacity;
    bool full; /* a name was left out: XREF_MAX_NAMES */
} names_t;

static void names_free(names_t *n) {
    for (int i = 0; i < n->count; i++) {
        free(n->items[i]);
    }
    free(n->items);
    memset(n, 0, sizeof(*n));
}

/* Letters, digits, '_', '$', '.' and those of a chain: safe in a literal. */
static bool is_chain_text(const char *s) {
    for (const char *p = s; *p; p++) {
        if (!isalnum((unsigned char)*p) && !strchr("_$.#@()", *p)) {
            return false;
        }
    }
    return s[0] != '\0';
}

/* Append s, which it takes, unless it is there. -1 on OOM. */
static int names_take(names_t *n, char *s) {
    if (!s) {
        return -1;
    }
    bool skip = false;
    for (int i = 0; i < n->count && !skip; i++) {
        skip = strcmp(n->items[i], s) == 0;
    }
    if (!skip && n->count >= XREF_MAX_NAMES) {
        n->full = true;
        skip = true;
    }
    if (skip) {
        free(s);
        return 0;
    }
    if (n->count == n->capacity) {
        int capacity = n->capacity ? n->capacity * 2 : 16;
        char **items = realloc(n->items, (size_t)capacity * sizeof(*items));
        if (!items) {
            free(s);
            return -1;
        }
        n->items = items;
        n->capacity = capacity;
    }
    n->items[n->count++] = s;
    return 0;
}

static char *text_of(const char *a, const char *sep, const char *b) {
    size_t size = strlen(a) + strlen(sep) + strlen(b) + 1;
    char *s = malloc(size);
    if (s) {
        (void)snprintf(s, size, "%s%s%s", a, sep, b);
    }
    return s;
}

/* Append `<a>` or `<a>.<b>` unless it is there or no full name. -1 on OOM. */
static int names_add(names_t *n, const char *a, const char *b) {
    char *s = text_of(a, b ? "." : "", b ? b : "");
    if (s && !cbm_neo4j_xref_is_full_name(s)) {
        free(s);
        return 0;
    }
    return names_take(n, s);
}

/* ── Queries ────────────────────────────────────────────────────── */

typedef struct {
    const char *db_path;
    const char *project;
    char *err;
    size_t err_sz;
} xref_conn_t;

/* Run head + ['name', ...] + tail. The names passed cbm_neo4j_xref_is_full_name
 * or is_chain_text, so none can end its literal. */
static int xref_run(const xref_conn_t *c, const char *head, const names_t *names, int from,
                    const char *tail, cbm_cypher_result_t *out) {
    memset(out, 0, sizeof(*out));
    size_t size = strlen(head) + strlen(tail) + 3;
    for (int i = from; i < names->count; i++) {
        size += strlen(names->items[i]) + 3;
    }
    char *q = malloc(size);
    if (!q) {
        (void)snprintf(c->err, c->err_sz, "out of memory");
        return -1;
    }
    size_t at = (size_t)snprintf(q, size, "%s[", head);
    for (int i = from; i < names->count; i++) {
        at += (size_t)snprintf(q + at, size - at, "%s'%s'", i > from ? "," : "", names->items[i]);
    }
    (void)snprintf(q + at, size - at, "]%s", tail);
    int rc = cbm_neo4j_native_query_ex(c->db_path, c->project, q, 0, true, out);
    free(q);
    if (rc != 0) {
        (void)snprintf(c->err, c->err_sz, "%s", out->error ? out->error : "Neo4j query failed");
        cbm_cypher_result_free(out);
        memset(out, 0, sizeof(*out));
    }
    return rc;
}

/* The published generation of each row's project, then the shared columns. */
#define XREF_PUBLISHED "MATCH (p:CbmProject {name: c.db, gen: c.gen}) "
#define XREF_ROWS(VIA)                                                                    \
    XREF_PUBLISHED                                                                        \
    "RETURN DISTINCT c.project AS project, c.qualified_name AS qualified_name, "          \
    "c.file_path AS file_path, c.start_line AS start_line, " VIA " AS via, c.fqn AS fqn " \
    "ORDER BY project, file_path, start_line, qualified_name, via"

/* Any use of a type: `com.acme.Order` itself, or `com.acme.Order.<member>`. */
#define XREF_TYPE_USES(FIELD)                                                             \
    " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_NAMES_INDEX "', '" FIELD \
    ":\"' + name + '\" OR " FIELD ":' + name + '.*') YIELD node AS c "                    \
    "UNWIND [x IN c." FIELD                                                               \
    " WHERE x = name OR x STARTS WITH name + '.'] AS used " XREF_ROWS("used")

/* The distinct chains that end in a member: END is what follows its name. */
#define XREF_CHAINS_TO(END, ESCAPED_END)                                             \
    " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_NAMES_INDEX         \
    "', 'ext_chains:' + name + '" ESCAPED_END "@*') YIELD node AS c " XREF_PUBLISHED \
    "UNWIND [x IN c.ext_chains WHERE x STARTS WITH name + '" END "@'] AS chain "     \
    "RETURN DISTINCT chain ORDER BY chain"

#define XREF_LOOKUP(FIELD)                                                                \
    " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_NAMES_INDEX "', '" FIELD \
    ":\"' + name + '\"') YIELD node AS c " XREF_ROWS("name")

/* Move src's rows to the end of dst (both of the same query shape). */
static int rows_append(cbm_cypher_result_t *dst, cbm_cypher_result_t *src) {
    if (!dst->rows) {
        *dst = *src;
        memset(src, 0, sizeof(*src));
        return 0;
    }
    if (src->row_count > 0) {
        const char ***rows =
            realloc(dst->rows, (size_t)(dst->row_count + src->row_count) * sizeof(*rows));
        if (!rows) {
            cbm_cypher_result_free(src);
            return -1;
        }
        dst->rows = rows;
        memcpy(rows + dst->row_count, src->rows, (size_t)src->row_count * sizeof(*rows));
        dst->row_count += src->row_count;
        src->row_count = 0;
    }
    cbm_cypher_result_free(src);
    return 0;
}

static int row_cmp(const void *a, const void *b) {
    static const int order[] = {0, 2, 3, 1, 4}; /* project, file, line, qn, via */
    enum { LINE = 3 };
    const char *const *x = *(const char *const *const *)a;
    const char *const *y = *(const char *const *const *)b;
    int c = 0;
    for (size_t i = 0; c == 0 && i < sizeof(order) / sizeof(order[0]); i++) {
        int k = order[i];
        long d = k == LINE ? strtol(x[k], NULL, 10) - strtol(y[k], NULL, 10) : 0;
        c = d != 0 ? (d < 0 ? -1 : 1) : strcmp(x[k], y[k]);
    }
    return c;
}

/* Several queries' rows in one order, each row once. */
static void rows_sort(cbm_cypher_result_t *r) {
    if (r->row_count < 2) {
        return;
    }
    qsort(r->rows, (size_t)r->row_count, sizeof(*r->rows), row_cmp);
    int w = 1;
    for (int i = 1; i < r->row_count; i++) {
        if (row_cmp(&r->rows[w - 1], &r->rows[i]) != 0) {
            r->rows[w++] = r->rows[i];
            continue;
        }
        for (int j = 0; j < r->col_count; j++) {
            free((void *)r->rows[i][j]);
        }
        free((void *)r->rows[i]);
    }
    r->row_count = w;
}

/* ── Subtypes ───────────────────────────────────────────────────── */

/* Types and what extends them: types.items[0..roots) are the ones asked for. */
typedef struct {
    names_t types;
    int roots;
    int (*links)[2]; /* parent, child: indexes into types */
    int link_count;
    int link_capacity;
    CBMHashTable *index; /* type -> its index + 1 */
} tree_t;

static void tree_free(tree_t *t) {
    names_free(&t->types);
    free(t->links);
    cbm_ht_free(t->index);
    memset(t, 0, sizeof(*t));
}

static int tree_find(const tree_t *t, const char *type) {
    return (int)(uintptr_t)cbm_ht_get(t->index, type) - 1;
}

/* The index of type, added unless it is there; -1 when it is left out (no full
 * name, or XREF_MAX_NAMES), -2 on OOM. */
static int tree_add(tree_t *t, const char *type) {
    int at = tree_find(t, type);
    if (at >= 0) {
        return at;
    }
    int before = t->types.count;
    if (names_add(&t->types, type, NULL) != 0) {
        return -2;
    }
    if (t->types.count == before) {
        return -1;
    }
    (void)cbm_ht_set(t->index, t->types.items[before], (void *)(uintptr_t)(before + 1));
    return before;
}

static int tree_link(tree_t *t, int parent, int child) {
    if (t->link_count == t->link_capacity) {
        int capacity = t->link_capacity ? t->link_capacity * 2 : 64;
        int(*links)[2] = realloc(t->links, (size_t)capacity * sizeof(*links));
        if (!links) {
            return -1;
        }
        t->links = links;
        t->link_capacity = capacity;
    }
    t->links[t->link_count][0] = parent;
    t->links[t->link_count++][1] = child;
    return 0;
}

/* Add every subtype of the roots, in this and in other projects, level by level.
 * The rows go to *rows when it is set. */
static int tree_grow(const xref_conn_t *c, tree_t *t, cbm_cypher_result_t *rows) {
    int from = 0;
    for (int level = 0; level < XREF_MAX_LEVELS && from < t->types.count; level++) {
        cbm_cypher_result_t found[2];
        if (xref_run(c, "UNWIND ", &t->types, from, XREF_LOOKUP("ext_bases"), &found[0]) != 0) {
            return -1;
        }
        if (xref_run(c, "MATCH (b:CbmNode) WHERE b.fqn IN ", &t->types, from,
                     " MATCH (b)<-[:INHERITS|IMPLEMENTS]-(c:CbmNode) " XREF_ROWS("b.fqn"),
                     &found[1]) != 0) {
            cbm_cypher_result_free(&found[0]);
            return -1;
        }
        from = t->types.count;
        int rc = 0;
        for (int f = 0; f < 2; f++) {
            for (int i = 0; i < found[f].row_count && rc == 0; i++) {
                int parent = tree_find(t, found[f].rows[i][XREF_COL_VIA]);
                int child = tree_add(t, found[f].rows[i][XREF_COL_NAME]);
                rc = child == -2 ? -1 : child < 0 || parent < 0 ? 0 : tree_link(t, parent, child);
            }
            if (rc == 0 && rows) {
                rc = rows_append(rows, &found[f]);
            } else {
                cbm_cypher_result_free(&found[f]);
            }
        }
        if (rc != 0) {
            return -1;
        }
    }
    return 0;
}

/* The declarations of member in the types of the tree. Two more columns than
 * XREF_ROWS: the node's label and its number of parameters. */
enum { DECL_COL_LABEL = 6, DECL_COL_PARAMS = 7 };
static int tree_declarations(const xref_conn_t *c, const tree_t *t, const char *member,
                             cbm_cypher_result_t *out, bool *partial) {
    names_t members = {0};
    int rc = 0;
    memset(out, 0, sizeof(*out));
    for (int i = 0; i < t->types.count && rc == 0; i++) {
        rc = names_add(&members, t->types.items[i], member);
    }
    if (rc == 0 && members.count > 0) {
        rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &members, 0,
                      " " XREF_PUBLISHED "RETURN DISTINCT c.project AS project, "
                      "c.qualified_name AS qualified_name, c.file_path AS file_path, "
                      "c.start_line AS start_line, c.fqn AS via, c.fqn AS fqn, c.label AS label, "
                      "coalesce(toString(c.param_count), '') AS params "
                      "ORDER BY project, file_path, start_line, qualified_name",
                      out);
    }
    *partial = *partial || members.full;
    names_free(&members);
    return rc;
}

static bool is_method_label(const char *label) {
    return strcmp(label, "Method") == 0 || strcmp(label, "Function") == 0;
}

/* The type a declaration's row belongs to, as its index in the tree. */
static int declaring_type(const tree_t *t, const char *fqn) {
    char *type = text_of(fqn, "", "");
    if (!type) {
        return -1;
    }
    *strrchr(type, '.') = '\0';
    int at = tree_find(t, type);
    free(type);
    return at;
}

/* The parameter counts of the method asked for: its overloads in the roots. */
typedef struct {
    bool known; /* false: the roots' method is not indexed, any count may be it */
    bool field; /* the roots have a field of the name, and no method */
    bool count[64];
} arity_t;

static long param_count(const char *const *row) {
    long n = row[DECL_COL_PARAMS][0] ? strtol(row[DECL_COL_PARAMS], NULL, 10) : -1;
    return n < (long)sizeof(((arity_t *)0)->count) ? n : -1;
}

static arity_t root_arity(const tree_t *t, const cbm_cypher_result_t *declarations) {
    arity_t a = {0};
    bool method = false;
    for (int i = 0; i < declarations->row_count; i++) {
        const char *const *row = (const char *const *)declarations->rows[i];
        int at = declaring_type(t, row[XREF_COL_NAME]);
        long n = param_count(row);
        if (at < 0 || at >= t->roots) {
            continue;
        }
        if (!is_method_label(row[DECL_COL_LABEL])) {
            a.field = true;
            continue;
        }
        method = true;
        if (n >= 0) {
            a.count[n] = true;
            a.known = true;
        }
    }
    a.field = a.field && !method;
    return a;
}

/* Whether a method below the roots declares theirs again, not an overload. */
static bool same_arity(const arity_t *a, const char *const *row) {
    long n = param_count(row);
    return !a->known || n < 0 || a->count[n];
}

/* Append to *used `<type>.<member>` for the roots and every subtype that has the
 * member from them. One that declares it again ends its branch: a use on it is
 * none of the parent's. A field does not hide a method, nor the reverse; with an
 * overload, the name alone does not say which one is used, so both count. */
static int tree_users(const tree_t *t, const char *member, const cbm_cypher_result_t *declarations,
                      bool method, names_t *used) {
    enum { REACHED = 1, DECLARES = 2 };
    int count = t->types.count;
    arity_t arity = root_arity(t, declarations);
    unsigned char *state = calloc((size_t)count + 1, 1);
    if (!state) {
        return -1;
    }
    for (int i = 0; i < declarations->row_count; i++) {
        const char *const *row = (const char *const *)declarations->rows[i];
        int at = is_method_label(row[DECL_COL_LABEL]) == method
                     ? declaring_type(t, row[XREF_COL_NAME])
                     : -1;
        if (at >= t->roots && (!method || same_arity(&arity, row))) {
            state[at] = DECLARES;
        }
    }
    memset(state, REACHED, (size_t)t->roots);
    for (bool more = true; more;) {
        more = false;
        for (int i = 0; i < t->link_count; i++) {
            if (state[t->links[i][0]] == REACHED && state[t->links[i][1]] == 0) {
                state[t->links[i][1]] = REACHED;
                more = true;
            }
        }
    }
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        rc = state[i] == REACHED ? names_add(used, t->types.items[i], member) : 0;
    }
    free(state);
    return rc;
}

/* Keep of the declarations those that override the roots' method: methods below
 * them with as many parameters. (Not known here: `private` and `static`.) */
static void keep_overrides(const tree_t *t, cbm_cypher_result_t *declarations) {
    arity_t arity = root_arity(t, declarations);
    int w = 0;
    for (int i = 0; i < declarations->row_count; i++) {
        const char *const *row = (const char *const *)declarations->rows[i];
        if (!arity.field && is_method_label(row[DECL_COL_LABEL]) && same_arity(&arity, row) &&
            declaring_type(t, row[XREF_COL_NAME]) >= t->roots) {
            declarations->rows[w++] = declarations->rows[i];
            continue;
        }
        for (int j = 0; j < declarations->col_count; j++) {
            free((void *)declarations->rows[i][j]);
        }
        free((void *)declarations->rows[i]);
    }
    declarations->row_count = w;
}

/* ── The names a member or type is used by ──────────────────────── */

void cbm_neo4j_xref_free(cbm_neo4j_xref_t *x) {
    cbm_cypher_result_free(&x->callers);
    cbm_cypher_result_free(&x->uses);
    cbm_cypher_result_free(&x->overrides);
    cbm_cypher_result_free(&x->subtypes);
    memset(x, 0, sizeof(*x));
}

/* The member part of a full name: the last segment, when it is no type. After a
 * type, `FOO_BAR` is a constant. */
static const char *member_of(const char *full) {
    const char *last = strrchr(full, '.') + 1;
    if (!isupper((unsigned char)*last)) {
        return last;
    }
    const char *before = last - 1;
    while (before > full && before[-1] != '.') {
        before--;
    }
    bool constant = isupper((unsigned char)*before) != 0;
    for (const char *p = last; *p; p++) {
        constant = constant && !islower((unsigned char)*p);
    }
    return constant ? last : NULL;
}

static bool same_member(const char *a, const char *b) {
    return a == b || (a && b && strcmp(a, b) == 0);
}

/* The names the uses of what was asked for go by. */
typedef struct {
    names_t calls; /* as a method */
    names_t reads; /* as a field or constant */
    names_t types;
} used_t;

/* Collect, for names[at] and every later name of the same member (or, like it,
 * of no member), the names their uses go by. One walk for all of them: a short
 * name such as `getId` has a definition in many types. */
static int collect_names(const xref_conn_t *c, const char *const *names, int count, int at,
                         used_t *used, cbm_neo4j_xref_t *out) {
    const char *member = member_of(names[at]);
    bool constant = member && isupper((unsigned char)*member);
    tree_t tree = {.index = cbm_ht_create(0)};
    int rc = tree.index ? 0 : -1;
    for (int i = at; i < count && rc == 0; i++) {
        if (!cbm_neo4j_xref_is_full_name(names[i]) || !same_member(member, member_of(names[i]))) {
            continue;
        }
        char *type = text_of(names[i], "", "");
        if (type && member) {
            type[member_of(names[i]) - 1 - names[i]] = '\0';
        }
        rc = type && tree_add(&tree, type) != -2 ? 0 : -1;
        free(type);
        /* `Outer.DTO` is spelled as a constant and may be a type. */
        rc = rc == 0 && (!member || constant) ? names_add(&used->types, names[i], NULL) : rc;
    }
    tree.roots = tree.types.count;
    rc = rc == 0 ? tree_grow(c, &tree, member ? NULL : &out->subtypes) : rc;
    if (rc == 0 && member) {
        cbm_cypher_result_t declarations;
        rc = tree_declarations(c, &tree, member, &declarations, &out->partial);
        rc = rc == 0 ? tree_users(&tree, member, &declarations, false, &used->reads) : rc;
        if (rc == 0 && !constant) {
            rc = tree_users(&tree, member, &declarations, true, &used->calls);
            keep_overrides(&tree, &declarations);
            rc = rc == 0 ? rows_append(&out->overrides, &declarations) : rc;
        }
        cbm_cypher_result_free(&declarations);
    }
    out->partial = out->partial || tree.types.full;
    tree_free(&tree);
    return rc;
}

/* ── Chains ─────────────────────────────────────────────────────── */

/* One member of one type, and where it leads. */
typedef struct {
    char *key;        /* `com.lib.A#getB()` */
    names_t at;       /* the types to look in: A, then its parents, ... */
    names_t leads_to; /* type_fqn of the member */
    bool found;
} step_t;

typedef struct {
    step_t *items;
    int count;
    int capacity;
    CBMHashTable *by_key; /* key -> index + 1 */
    int resolved;         /* the steps before it are looked up */
    bool full;            /* one was left out: XREF_MAX_STEPS */
} steps_t;

static void steps_free(steps_t *s) {
    for (int i = 0; i < s->count; i++) {
        names_free(&s->items[i].at);
        names_free(&s->items[i].leads_to);
        free(s->items[i].key);
    }
    free(s->items);
    cbm_ht_free(s->by_key);
}

static step_t *steps_find(const steps_t *s, const char *key) {
    size_t at = (size_t)(uintptr_t)cbm_ht_get(s->by_key, key);
    return at > 0 ? &s->items[at - 1] : NULL;
}

/* Remember that member of type is to be looked up. */
static int steps_want(steps_t *s, const char *type, const char *member) {
    char *key = text_of(type, "#", member);
    if (!key || steps_find(s, key)) {
        free(key);
        return key ? 0 : -1;
    }
    if (s->count == XREF_MAX_STEPS) {
        s->full = true;
        free(key);
        return 0;
    }
    if (s->count == s->capacity) {
        int capacity = s->capacity ? s->capacity * 2 : 64;
        step_t *items = realloc(s->items, (size_t)capacity * sizeof(*items));
        if (!items) {
            free(key);
            return -1;
        }
        s->items = items;
        s->capacity = capacity;
    }
    step_t *step = &s->items[s->count++];
    *step = (step_t){.key = key};
    (void)cbm_ht_set(s->by_key, key, (void *)(uintptr_t)s->count);
    return names_add(&step->at, type, NULL);
}

enum { XREF_NAME_BUF = 256 };

/* What a step can be declared as, one lookup after the other. A getter that has
 * no node is one Lombok writes: its field, `b` or `B` for getB() and isB(). */
typedef enum { STEP_OWN_NAME, STEP_FIELD, STEP_FIELD_AS_SPELLED, STEP_LOOKUPS } step_lookup_t;

/* The name of the step's member under this lookup. False when it has none. */
static bool step_name(const step_t *step, step_lookup_t lookup, char *out, size_t size) {
    const char *member = strchr(step->key, XREF_STEP) + 1;
    size_t n = strcspn(member, "(");
    size_t skip = 0;
    if (lookup != STEP_OWN_NAME) {
        skip = strncmp(member, "get", 3) == 0 ? 3 : strncmp(member, "is", 2) == 0 ? 2 : 0;
        if (skip == 0 || member[n] != '(' || n <= skip || !isupper((unsigned char)member[skip])) {
            return false;
        }
    }
    if (n - skip >= size) {
        return false;
    }
    (void)snprintf(out, size, "%.*s", (int)(n - skip), member + skip);
    if (lookup == STEP_FIELD) {
        out[0] = (char)tolower((unsigned char)out[0]);
    }
    return true;
}

/* Whether a node of this label is what the step means. */
static bool step_accepts(const step_t *step, step_lookup_t lookup, const char *label) {
    bool call = lookup == STEP_OWN_NAME && step->key[strlen(step->key) - 1] == ')';
    return is_method_label(label) == call;
}

/* First column -> its first row + 1, of rows that come by that column. */
static CBMHashTable *first_rows(const cbm_cypher_result_t *r) {
    CBMHashTable *first = cbm_ht_create(0);
    for (int i = 0; first && i < r->row_count; i++) {
        if (i == 0 || strcmp(r->rows[i - 1][0], r->rows[i][0]) != 0) {
            (void)cbm_ht_set(first, r->rows[i][0], (void *)(uintptr_t)(i + 1));
        }
    }
    return first;
}

/* Take the declarations found in r (fqn, label, one type_fqn) into the steps. */
static int steps_take_found(steps_t *s, int from, int to, step_lookup_t lookup,
                            const cbm_cypher_result_t *r) {
    CBMHashTable *first = first_rows(r);
    int rc = first ? 0 : -1;
    for (int i = from; i < to && rc == 0; i++) {
        step_t *step = &s->items[i];
        char name[XREF_NAME_BUF];
        if (step->found || !step_name(step, lookup, name, sizeof(name))) {
            continue;
        }
        for (int t = 0; t < step->at.count && rc == 0; t++) {
            char *fqn = text_of(step->at.items[t], ".", name);
            size_t row = fqn ? (size_t)(uintptr_t)cbm_ht_get(first, fqn) : 0;
            rc = fqn ? 0 : -1;
            for (; row > 0 && (int)row <= r->row_count && rc == 0 &&
                   strcmp(r->rows[row - 1][0], fqn) == 0;
                 row++) {
                const char *const *cells = (const char *const *)r->rows[row - 1];
                if (step_accepts(step, lookup, cells[1])) {
                    step->found = true;
                    rc = cells[2][0] ? names_take(&step->leads_to, text_of(cells[2], "", "")) : 0;
                }
            }
            free(fqn);
        }
    }
    cbm_ht_free(first);
    return rc;
}

/* For the steps still open, go from each type to its parents. */
static int steps_climb(const xref_conn_t *c, steps_t *s, int from, int to, names_t *types) {
    cbm_cypher_result_t r;
    int rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", types, 0,
                      " " XREF_PUBLISHED "UNWIND coalesce(c.ext_bases, []) + "
                      "[(c)-[:INHERITS|IMPLEMENTS]->(b) | b.fqn] AS parent "
                      "WITH c, parent WHERE parent IS NOT NULL "
                      "RETURN DISTINCT c.fqn AS fqn, parent ORDER BY fqn, parent",
                      &r);
    if (rc != 0) {
        return rc;
    }
    CBMHashTable *first = first_rows(&r);
    rc = first ? 0 : -1;
    for (int i = from; i < to && rc == 0; i++) {
        step_t *step = &s->items[i];
        names_t up = {0};
        for (int t = 0; t < step->at.count && !step->found && rc == 0; t++) {
            const char *type = step->at.items[t];
            size_t row = (size_t)(uintptr_t)cbm_ht_get(first, type);
            for (; row > 0 && (int)row <= r.row_count && rc == 0 &&
                   strcmp(r.rows[row - 1][0], type) == 0;
                 row++) {
                rc = names_add(&up, r.rows[row - 1][1], NULL);
            }
        }
        names_free(&step->at);
        step->at = up;
    }
    cbm_ht_free(first);
    cbm_cypher_result_free(&r);
    return rc;
}

/* One lookup of the steps [from, to): in their type, then in its parents. */
static int steps_look_up(const xref_conn_t *c, steps_t *s, int from, int to, step_lookup_t lookup) {
    int rc = 0;
    for (int i = from; i < to && rc == 0 && lookup != STEP_OWN_NAME; i++) {
        step_t *step = &s->items[i]; /* back to the first type */
        names_free(&step->at);
        char *type = text_of(step->key, "", "");
        if (type) {
            type[strcspn(type, "#")] = '\0';
        }
        rc = !type ? -1 : step->found ? 0 : names_add(&step->at, type, NULL);
        free(type);
    }
    for (int level = 0; level < XREF_MAX_LEVELS && rc == 0; level++) {
        names_t names = {0};
        names_t types = {0};
        for (int i = from; i < to && rc == 0; i++) {
            const step_t *step = &s->items[i];
            char name[XREF_NAME_BUF];
            if (step->found || !step_name(step, lookup, name, sizeof(name))) {
                continue;
            }
            for (int t = 0; t < step->at.count && rc == 0; t++) {
                rc = names_add(&types, step->at.items[t], NULL);
                rc = rc == 0 ? names_add(&names, step->at.items[t], name) : rc;
            }
        }
        s->full = s->full || names.full || types.full;
        bool done = types.count == 0;
        cbm_cypher_result_t r = {0};
        if (rc == 0 && !done) {
            rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &names, 0,
                          " " XREF_PUBLISHED
                          "UNWIND CASE WHEN c.label IN ['Class', 'Interface', 'Enum'] "
                          "THEN [c.fqn] ELSE coalesce(c.type_fqn, ['']) END AS type "
                          "RETURN DISTINCT c.fqn AS fqn, c.label AS label, type "
                          "ORDER BY fqn, label, type",
                          &r);
            rc = rc == 0 ? steps_take_found(s, from, to, lookup, &r) : rc;
            rc = rc == 0 ? steps_climb(c, s, from, to, &types) : rc;
        }
        cbm_cypher_result_free(&r);
        names_free(&names);
        names_free(&types);
        if (done) {
            break;
        }
    }
    return rc;
}

/* Look up the steps added since the last call. `Codes.CARD.OPEN` is a chain too,
 * by its spelling: a CARD that turns out to be a nested type leads to itself. */
static int steps_resolve(const xref_conn_t *c, steps_t *s) {
    int rc = 0;
    for (int from = s->resolved; from < s->count && rc == 0; from += XREF_STEP_BATCH) {
        int to = from + XREF_STEP_BATCH < s->count ? from + XREF_STEP_BATCH : s->count;
        for (int lookup = STEP_OWN_NAME; lookup < STEP_LOOKUPS && rc == 0; lookup++) {
            rc = steps_look_up(c, s, from, to, (step_lookup_t)lookup);
        }
    }
    s->resolved = s->count;
    return rc;
}

/* What a method of a JDK container returns: its element, another container of
 * them, or something else ('\0'). */
static char container_step(const char *member) {
    static const char *const element[] = {"get()",      "getValue()", "next()",    "remove()",
                                          "orElse()",   "poll()",     "peek()",    "orElseThrow()",
                                          "element()",  "getFirst()", "getLast()", "orElseGet()",
                                          "first()",    "last()",     "pop()",     "firstElement()",
                                          "previous()", "join()",     NULL};
    static const char *const same[] = {"iterator()",  "listIterator()",   "stream()", "values()",
                                       "entrySet()",  "subList()",        "filter()", "sorted()",
                                       "findFirst()", "findAny()",        "limit()",  "skip()",
                                       "distinct()",  "parallelStream()", NULL};
    for (int i = 0; element[i]; i++) {
        if (strcmp(element[i], member) == 0) {
            return 'e';
        }
    }
    for (int i = 0; same[i]; i++) {
        if (strcmp(same[i], member) == 0) {
            return 's';
        }
    }
    return '\0';
}

typedef struct {
    names_t types;    /* where the steps so far lead */
    const char *rest; /* the steps left, "" at the end */
} chain_t;

/* The next step of a chain into buf. */
static bool chain_step(const chain_t *chain, char *buf, size_t size) {
    size_t n = strcspn(chain->rest, "#");
    if (n == 0 || n >= size) {
        return false;
    }
    (void)snprintf(buf, size, "%.*s", (int)n, chain->rest);
    return true;
}

/* Take every chain one step on. */
static int chains_advance(const steps_t *s, chain_t *chains, int count) {
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        chain_t *chain = &chains[i];
        char member[XREF_NAME_BUF];
        if (!chain_step(chain, member, sizeof(member))) {
            continue;
        }
        names_t next = {0};
        for (int t = 0; t < chain->types.count && rc == 0; t++) {
            const char *type = chain->types.items[t];
            if (type[0] == XREF_CONTAINER) {
                char kind = container_step(member);
                rc = kind ? names_take(&next, text_of(type + (kind == 'e' ? 1 : 0), "", "")) : 0;
                continue;
            }
            char *key = text_of(type, "#", member);
            const step_t *step = key ? steps_find(s, key) : NULL;
            rc = key ? 0 : -1;
            for (int k = 0; step && k < step->leads_to.count && rc == 0; k++) {
                rc = names_take(&next, text_of(step->leads_to.items[k], "", ""));
            }
            free(key);
        }
        names_free(&chain->types);
        chain->types = next;
        chain->rest += strcspn(chain->rest, "#");
        chain->rest += *chain->rest == XREF_STEP;
    }
    return rc;
}

/* Follow text[i], a chain as stored, to the types its last member belongs to:
 * out[i], which starts empty. */
static int chains_follow(const xref_conn_t *c, const char *const *text, int count, chain_t *out,
                         bool *partial) {
    steps_t s = {.by_key = cbm_ht_create(0)};
    int rc = s.by_key ? 0 : -1;
    for (int i = 0; i < count && rc == 0; i++) {
        const char *type = strchr(text[i], XREF_MEMBER_END);
        const char *step = type ? strchr(type, XREF_STEP) : NULL;
        out[i].rest = "";
        if (step) {
            char *first = text_of(type + 1, "", "");
            if (!first) {
                rc = -1;
                break;
            }
            first[step - type - 1] = '\0';
            rc = names_add(&out[i].types, first, NULL);
            out[i].rest = step + 1;
            free(first);
        }
    }
    bool more = true;
    while (more && rc == 0) {
        more = false;
        char member[XREF_NAME_BUF];
        for (int i = 0; i < count && rc == 0; i++) {
            if (!chain_step(&out[i], member, sizeof(member))) {
                continue;
            }
            more = true;
            for (int t = 0; t < out[i].types.count && rc == 0; t++) {
                const char *type = out[i].types.items[t];
                rc = type[0] == XREF_CONTAINER ? 0 : steps_want(&s, type, member);
            }
        }
        if (more && rc == 0) {
            rc = steps_resolve(c, &s);
            rc = rc == 0 ? chains_advance(&s, out, count) : rc;
        }
    }
    *partial = *partial || s.full;
    steps_free(&s);
    return rc;
}

static void chains_free(chain_t *chains, int count) {
    for (int i = 0; chains && i < count; i++) {
        names_free(&chains[i].types);
    }
    free(chains);
}

/* A set of the last steps a chain to one of the types can have: `getB()` for a
 * method that returns it, `b` and a getter for a field. *any_container: also the
 * element of a JDK container. Few of the chains that end in a frequent name such
 * as getValue() pass, so only those are followed. */
static int last_steps(const xref_conn_t *c, const names_t *used, names_t *steps, CBMHashTable *set,
                      bool *any_container) {
    names_t types = {0};
    int rc = 0;
    for (int i = 0; i < used->count && rc == 0; i++) {
        char *type = text_of(used->items[i], "", "");
        if (!type) {
            rc = -1;
            break;
        }
        *strrchr(type, '.') = '\0';
        /* `Codes.CARD`: a nested type is a step by its own name. */
        rc = names_take(steps, text_of(strrchr(type, '.') + 1, "", ""));
        rc = rc == 0 ? names_add(&types, type, NULL) : rc;
        free(type);
    }
    cbm_cypher_result_t r = {0};
    if (rc == 0 && types.count > 0) {
        rc = xref_run(c, "UNWIND ", &types, 0,
                      " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_NAMES_INDEX
                      "', 'type_fqn:\"' + name + '\" OR type_fqn:\"[' + name + '\"') "
                      "YIELD node AS c " XREF_PUBLISHED
                      "RETURN DISTINCT c.name AS member, c.label AS label, "
                      "any(t IN c.type_fqn WHERE t = '[' + name) AS container "
                      "ORDER BY member, label, container",
                      &r);
    }
    for (int i = 0; i < r.row_count && rc == 0; i++) {
        const char *name = r.rows[i][0];
        *any_container = *any_container || strcmp(r.rows[i][2], "true") == 0;
        if (is_method_label(r.rows[i][1])) {
            rc = names_take(steps, text_of(name, "", "()"));
            continue;
        }
        if (!name[0]) {
            continue;
        }
        char capital[2] = {(char)toupper((unsigned char)name[0]), '\0'};
        static const char *const getters[] = {"get", "is"};
        rc = names_take(steps, text_of(name, "", ""));
        for (int g = 0; g < 2 && rc == 0; g++) {
            char *head = text_of(getters[g], capital, name + 1);
            rc = head ? names_take(steps, text_of(head, "", "()")) : -1;
            free(head);
        }
    }
    for (int i = 0; i < steps->count && rc == 0; i++) {
        (void)cbm_ht_set(set, steps->items[i], steps->items[i]);
    }
    cbm_cypher_result_free(&r);
    names_free(&types);
    return rc;
}

/* Append to *rows the uses of used[] (`com.lib.B.getC`) at the end of a chain,
 * `getC()@...` when call, else `FOO@...`. Their via is the name used. */
static int collect_chained(const xref_conn_t *c, const names_t *used, bool call,
                           cbm_cypher_result_t *rows, bool *partial) {
    names_t members = {0};
    cbm_cypher_result_t found = {0};
    int rc = 0;
    for (int i = 0; i < used->count && rc == 0; i++) {
        const char *member = strrchr(used->items[i], '.') + 1;
        rc = is_chain_text(member) ? names_take(&members, text_of(member, "", "")) : 0;
    }
    if (rc == 0 && members.count > 0) {
        rc = xref_run(c, "UNWIND ", &members, 0,
                      call ? XREF_CHAINS_TO("()", "\\\\(\\\\)") : XREF_CHAINS_TO("", ""), &found);
    }
    names_free(&members);
    names_t steps = {0};
    CBMHashTable *last = cbm_ht_create(0);
    bool any_container = false;
    rc = rc == 0 && !last ? -1 : rc;
    rc = rc == 0 && found.row_count > 0 ? last_steps(c, used, &steps, last, &any_container) : rc;
    int count = rc == 0 ? found.row_count : 0;
    const char **text = calloc((size_t)count + 1, sizeof(*text));
    chain_t *chains = calloc((size_t)count + 1, sizeof(*chains));
    CBMHashTable *names = cbm_ht_create(0);
    CBMHashTable *via = cbm_ht_create(0); /* chain -> the used name it reaches */
    names_t hits = {0};
    rc = rc == 0 && (!text || !chains || !names || !via) ? -1 : rc;
    for (int i = 0; i < used->count && rc == 0; i++) {
        (void)cbm_ht_set(names, used->items[i], used->items[i]);
    }
    int kept = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        const char *step = strrchr(found.rows[i][0], XREF_STEP);
        if (step &&
            (cbm_ht_has(last, step + 1) || (any_container && container_step(step + 1) == 'e'))) {
            text[kept++] = found.rows[i][0];
        }
    }
    count = kept;
    *partial = *partial || steps.full;
    cbm_ht_free(last);
    names_free(&steps);
    rc = rc == 0 ? chains_follow(c, text, count, chains, partial) : rc;
    for (int i = 0; i < count && rc == 0; i++) {
        size_t n = strcspn(text[i], "(@");
        /* A step too long to follow leaves the rest of its chain. */
        for (int t = 0; !chains[i].rest[0] && t < chains[i].types.count && rc == 0; t++) {
            char *name = text_of(chains[i].types.items[t], ".", text[i]);
            if (!name) {
                rc = -1;
                break;
            }
            name[strlen(chains[i].types.items[t]) + 1 + n] = '\0';
            const char *hit = cbm_ht_get(names, name);
            free(name);
            if (hit && is_chain_text(text[i])) {
                rc = names_take(&hits, text_of(text[i], "", ""));
                (void)cbm_ht_set(via, text[i], (void *)hit);
            }
        }
    }
    *partial = *partial || hits.full || found.truncated;
    if (rc == 0 && hits.count > 0) {
        cbm_cypher_result_t r;
        rc = xref_run(c, "UNWIND ", &hits, 0, XREF_LOOKUP("ext_chains"), &r);
        for (int i = 0; rc == 0 && i < r.row_count; i++) {
            const char *name = cbm_ht_get(via, r.rows[i][XREF_COL_VIA]);
            char *copy = name ? text_of(name, "", "") : NULL;
            rc = name && !copy ? -1 : 0;
            if (copy) {
                free((void *)r.rows[i][XREF_COL_VIA]);
                r.rows[i][XREF_COL_VIA] = copy;
            }
        }
        if (rc == 0) {
            rc = rows_append(rows, &r);
        } else {
            cbm_cypher_result_free(&r);
        }
    }
    names_free(&hits);
    cbm_ht_free(names);
    cbm_ht_free(via);
    chains_free(chains, count);
    free(text);
    cbm_cypher_result_free(&found);
    return rc;
}

/* The rows of names[] under the property field, then those of a type's. */
static int collect_rows(const xref_conn_t *c, const names_t *used, const char *lookup,
                        const names_t *types, const char *type_lookup, cbm_cypher_result_t *rows) {
    cbm_cypher_result_t r;
    int rc = 0;
    if (used->count > 0) {
        rc = xref_run(c, "UNWIND ", used, 0, lookup, &r);
        rc = rc == 0 ? rows_append(rows, &r) : rc;
    }
    if (rc == 0 && types->count > 0) {
        rc = xref_run(c, "UNWIND ", types, 0, type_lookup, &r);
        rc = rc == 0 ? rows_append(rows, &r) : rc;
    }
    return rc;
}

/* ── Entry points ───────────────────────────────────────────────── */

int cbm_neo4j_xref_uses(const char *db_path, const char *project, const char *const *names,
                        int count, cbm_neo4j_xref_t *out, char *err, size_t err_sz) {
    memset(out, 0, sizeof(*out));
    err[0] = '\0';
    xref_conn_t c = {.db_path = db_path, .project = project, .err = err, .err_sz = err_sz};
    used_t used = {0};
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        bool done = !cbm_neo4j_xref_is_full_name(names[i]);
        for (int k = 0; k < i && !done; k++) {
            done = cbm_neo4j_xref_is_full_name(names[k]) &&
                   same_member(member_of(names[k]), member_of(names[i]));
        }
        rc = done ? 0 : collect_names(&c, names, count, i, &used, out);
    }
    if (rc == 0) {
        rc = collect_rows(&c, &used.calls, XREF_LOOKUP("ext_calls"), &used.types,
                          XREF_TYPE_USES("ext_calls"), &out->callers);
    }
    if (rc == 0) {
        rc = collect_rows(&c, &used.reads, XREF_LOOKUP("ext_uses"), &used.types,
                          XREF_TYPE_USES("ext_uses"), &out->uses);
    }
    if (rc == 0 && used.calls.count > 0) {
        rc = collect_chained(&c, &used.calls, true, &out->callers, &out->partial);
    }
    if (rc == 0 && used.reads.count > 0) {
        rc = collect_chained(&c, &used.reads, false, &out->uses, &out->partial);
    }
    out->partial = out->partial || used.calls.full || used.reads.full || used.types.full ||
                   out->callers.truncated || out->uses.truncated;
    names_free(&used.calls);
    names_free(&used.reads);
    names_free(&used.types);
    if (rc != 0) {
        cbm_neo4j_xref_free(out);
        if (!err[0]) {
            (void)snprintf(err, err_sz, "out of memory");
        }
        return rc;
    }
    rows_sort(&out->callers);
    rows_sort(&out->uses);
    rows_sort(&out->overrides);
    rows_sort(&out->subtypes);
    return 0;
}

int cbm_neo4j_xref_definitions(const char *db_path, const char *project, const char *const *names,
                               int count, cbm_cypher_result_t *out, char *err, size_t err_sz) {
    memset(out, 0, sizeof(*out));
    err[0] = '\0';
    xref_conn_t c = {.db_path = db_path, .project = project, .err = err, .err_sz = err_sz};
    names_t list = {0};
    bool partial = false;
    const char **chained = calloc((size_t)count + 1, sizeof(*chained));
    chain_t *chains = calloc((size_t)count + 1, sizeof(*chains));
    int chain_count = 0;
    int rc = chained && chains ? 0 : -1;
    for (int i = 0; i < count && rc == 0; i++) {
        if (strchr(names[i], XREF_MEMBER_END)) {
            chained[chain_count++] = names[i];
        } else {
            rc = names_add(&list, names[i], NULL);
        }
    }
    rc =
        rc == 0 && chain_count > 0 ? chains_follow(&c, chained, chain_count, chains, &partial) : rc;
    for (int i = 0; i < chain_count && rc == 0; i++) {
        char member[XREF_NAME_BUF];
        (void)snprintf(member, sizeof(member), "%.*s", (int)strcspn(chained[i], "(@"), chained[i]);
        for (int t = 0; !chains[i].rest[0] && t < chains[i].types.count && rc == 0; t++) {
            rc = names_add(&list, chains[i].types.items[t], member);
        }
    }
    chains_free(chains, chain_count);
    free(chained);
    if (rc != 0 && err[0]) {
        /* the query's own message */
    } else if (rc != 0) {
        (void)snprintf(err, err_sz, "out of memory");
    } else if (list.count > 0) {
        rc = xref_run(&c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &list, 0, " " XREF_ROWS("c.fqn"),
                      out);
        out->truncated = out->truncated || partial || list.full;
    }
    names_free(&list);
    return rc;
}
