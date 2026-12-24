/*
 * neo4j_xref.c — The uses of a Java type or method across projects.
 *
 * No edge crosses two projects: a caller only keeps the full name of what it
 * calls (`ext_calls`) and a type that of its parents (`ext_bases`). One lookup
 * in the fulltext index finds the direct uses. A method is also called through
 * its subtypes (`invoice.getId()` for Base.getId), and those may live in other
 * projects again, so the subtypes are collected first, level by level.
 */
#include "neo4j/neo4j_xref.h"

#include "neo4j/neo4j_store.h"
#include "neo4j/neo4j_sync.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    XREF_MAX_LEVELS = 8,
    XREF_MAX_NAMES = 5000,
    XREF_COL_NAME = 5, /* sixth column of the internal queries */
};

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

/* Append `<a>` or `<a>.<b>` unless it is there or no full name. -1 on OOM. */
static int names_add(names_t *n, const char *a, const char *b) {
    size_t size = strlen(a) + (b ? strlen(b) + 1 : 0) + 1;
    char *s = malloc(size);
    if (!s) {
        return -1;
    }
    (void)snprintf(s, size, "%s%s%s", a, b ? "." : "", b ? b : "");
    bool skip = !cbm_neo4j_xref_is_full_name(s);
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

/* ── Queries ────────────────────────────────────────────────────── */

typedef struct {
    const char *db_path;
    const char *project;
    char *err;
    size_t err_sz;
} xref_conn_t;

/* Run head + ['name', ...] + tail. The names passed cbm_neo4j_xref_is_full_name,
 * so none can end its literal. */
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
#define XREF_ROWS(VIA)                                                                    \
    "MATCH (p:CbmProject {name: c.db, gen: c.gen}) "                                      \
    "RETURN DISTINCT c.project AS project, c.qualified_name AS qualified_name, "          \
    "c.file_path AS file_path, c.start_line AS start_line, " VIA " AS via, c.fqn AS fqn " \
    "ORDER BY project, file_path, start_line, qualified_name, via"

/* Any use of a type: `com.acme.Order` itself, or `com.acme.Order.<member>`. */
#define XREF_TYPE_USES                                                                         \
    " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_REFS_INDEX                    \
    "', 'ext_calls:\"' + name + '\" OR ext_calls:' + name + '.*') YIELD node AS c "            \
    "UNWIND [x IN c.ext_calls WHERE x = name OR x STARTS WITH name + '.'] AS used " XREF_ROWS( \
        "used")

#define XREF_LOOKUP(FIELD)                                                               \
    " AS name CALL db.index.fulltext.queryNodes('" CBM_NEO4J_EXT_REFS_INDEX "', '" FIELD \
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

/* Of the types added to *types since `from`, drop those that declare method:
 * a call on them, or on what extends them, is not a call of the parent's. */
static int drop_overriders(const xref_conn_t *c, names_t *types, int from, const char *method) {
    names_t members = {0};
    int rc = 0;
    for (int i = from; i < types->count && rc == 0; i++) {
        rc = names_add(&members, types->items[i], method);
    }
    cbm_cypher_result_t r = {0};
    if (rc == 0 && members.count > 0) {
        rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &members, 0, " " XREF_ROWS("c.fqn"),
                      &r);
    }
    int w = from;
    for (int i = from; i < types->count; i++) {
        size_t n = strlen(types->items[i]);
        bool declares = false;
        for (int k = 0; k < r.row_count && !declares; k++) {
            const char *fqn = r.rows[k][XREF_COL_NAME];
            declares = strncmp(fqn, types->items[i], n) == 0 && fqn[n] == '.' &&
                       strcmp(fqn + n + 1, method) == 0;
        }
        if (declares) {
            free(types->items[i]);
        } else {
            types->items[w++] = types->items[i];
        }
    }
    types->count = w;
    cbm_cypher_result_free(&r);
    names_free(&members);
    return rc;
}

/* Add every subtype of types[] to it, in this and in other projects; the rows
 * go to *rows when it is set. With method, a type that declares it ends its
 * branch. */
static int collect_subtypes(const xref_conn_t *c, names_t *types, const char *method,
                            cbm_cypher_result_t *rows) {
    int from = 0;
    for (int level = 0; level < XREF_MAX_LEVELS && from < types->count; level++) {
        cbm_cypher_result_t found[2];
        if (xref_run(c, "UNWIND ", types, from, XREF_LOOKUP("ext_bases"), &found[0]) != 0) {
            return -1;
        }
        if (xref_run(c, "MATCH (b:CbmNode) WHERE b.fqn IN ", types, from,
                     " MATCH (b)<-[:INHERITS|IMPLEMENTS]-(c:CbmNode) " XREF_ROWS("b.fqn"),
                     &found[1]) != 0) {
            cbm_cypher_result_free(&found[0]);
            return -1;
        }
        from = types->count;
        int rc = 0;
        for (int f = 0; f < 2; f++) {
            for (int i = 0; i < found[f].row_count && rc == 0; i++) {
                rc = names_add(types, found[f].rows[i][XREF_COL_NAME], NULL);
            }
            if (rc == 0 && rows) {
                rc = rows_append(rows, &found[f]);
            } else {
                cbm_cypher_result_free(&found[f]);
            }
        }
        if (rc == 0 && method) {
            rc = drop_overriders(c, types, from, method);
        }
        if (rc != 0) {
            return -1;
        }
    }
    return 0;
}

/* ── Entry points ───────────────────────────────────────────────── */

void cbm_neo4j_xref_free(cbm_neo4j_xref_t *x) {
    cbm_cypher_result_free(&x->callers);
    cbm_cypher_result_free(&x->subtypes);
    memset(x, 0, sizeof(*x));
}

/* The method part of a full name: the last segment, when it is no type. */
static const char *method_of(const char *full) {
    const char *last = strrchr(full, '.') + 1;
    return isupper((unsigned char)*last) ? NULL : last;
}

static bool same_method(const char *a, const char *b) {
    return a == b || (a && b && strcmp(a, b) == 0);
}

/* Collect, for names[at] and every later name of the same method (or, like it,
 * of no method), the names their uses go by. One walk for all of them: a short
 * name such as `getId` has a definition in many types. */
static int collect_names(const xref_conn_t *c, const char *const *names, int count, int at,
                         names_t *used, names_t *used_types, cbm_neo4j_xref_t *out) {
    const char *method = method_of(names[at]);
    names_t types = {0};
    int rc = 0;
    for (int i = at; i < count && rc == 0; i++) {
        if (!cbm_neo4j_xref_is_full_name(names[i]) || !same_method(method, method_of(names[i]))) {
            continue;
        }
        size_t n = method ? (size_t)(method_of(names[i]) - 1 - names[i]) : strlen(names[i]);
        char *type = malloc(n + 1);
        if (!type) {
            rc = -1;
            break;
        }
        memcpy(type, names[i], n);
        type[n] = '\0';
        rc = names_add(&types, type, NULL);
        free(type);
        rc = rc == 0 && !method ? names_add(used_types, names[i], NULL) : rc;
    }
    if (rc == 0) {
        rc = collect_subtypes(c, &types, method, method ? NULL : &out->subtypes);
    }
    for (int t = 0; t < types.count && method && rc == 0; t++) {
        rc = names_add(used, types.items[t], method);
    }
    out->partial = out->partial || types.full;
    names_free(&types);
    return rc;
}

int cbm_neo4j_xref_uses(const char *db_path, const char *project, const char *const *names,
                        int count, cbm_neo4j_xref_t *out, char *err, size_t err_sz) {
    memset(out, 0, sizeof(*out));
    err[0] = '\0';
    xref_conn_t c = {.db_path = db_path, .project = project, .err = err, .err_sz = err_sz};
    names_t used = {0};
    names_t used_types = {0};
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        bool done = !cbm_neo4j_xref_is_full_name(names[i]);
        for (int k = 0; k < i && !done; k++) {
            done = cbm_neo4j_xref_is_full_name(names[k]) &&
                   same_method(method_of(names[k]), method_of(names[i]));
        }
        rc = done ? 0 : collect_names(&c, names, count, i, &used, &used_types, out);
    }
    if (rc == 0 && used.count > 0) {
        rc = xref_run(&c, "UNWIND ", &used, 0, XREF_LOOKUP("ext_calls"), &out->callers);
    }
    if (rc == 0 && used_types.count > 0) {
        cbm_cypher_result_t r;
        rc = xref_run(&c, "UNWIND ", &used_types, 0, XREF_TYPE_USES, &r);
        rc = rc == 0 ? rows_append(&out->callers, &r) : rc;
    }
    out->partial = out->partial || used.full || used_types.full || out->callers.truncated;
    names_free(&used);
    names_free(&used_types);
    if (rc != 0) {
        cbm_neo4j_xref_free(out);
        if (!err[0]) {
            (void)snprintf(err, err_sz, "out of memory");
        }
        return rc;
    }
    rows_sort(&out->callers);
    rows_sort(&out->subtypes);
    return 0;
}

int cbm_neo4j_xref_definitions(const char *db_path, const char *project, const char *const *names,
                               int count, cbm_cypher_result_t *out, char *err, size_t err_sz) {
    memset(out, 0, sizeof(*out));
    err[0] = '\0';
    xref_conn_t c = {.db_path = db_path, .project = project, .err = err, .err_sz = err_sz};
    names_t list = {0};
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        rc = names_add(&list, names[i], NULL);
    }
    if (rc != 0) {
        (void)snprintf(err, err_sz, "out of memory");
    } else if (list.count > 0) {
        rc = xref_run(&c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &list, 0, " " XREF_ROWS("c.fqn"),
                      out);
    }
    names_free(&list);
    return rc;
}
