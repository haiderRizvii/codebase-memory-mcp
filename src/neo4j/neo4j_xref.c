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

/* Of the types added to *types since `from`, move those that declare member to
 * *ended: a use on them, or on what extends them, is none of the parent's. Their
 * declarations go to *rows. */
static int drop_overriders(const xref_conn_t *c, names_t *types, int from, const char *member,
                           names_t *ended, cbm_cypher_result_t *rows) {
    names_t members = {0};
    int rc = 0;
    for (int i = from; i < types->count && rc == 0; i++) {
        rc = names_add(&members, types->items[i], member);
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
                       strcmp(fqn + n + 1, member) == 0;
        }
        if (!declares) {
            types->items[w++] = types->items[i];
        } else if (names_take(ended, types->items[i]) != 0) {
            rc = -1;
        }
    }
    types->count = w;
    rc = rows_append(rows, &r) == 0 ? rc : -1;
    names_free(&members);
    return rc;
}

/* Add every subtype of types[] to it, in this and in other projects. Without
 * member, the rows go to *rows when it is set. With member, a type that declares
 * it ends its branch: it goes to *ended, its declaration to *rows. */
static int collect_subtypes(const xref_conn_t *c, names_t *types, const char *member,
                            names_t *ended, cbm_cypher_result_t *rows) {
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
            if (rc == 0 && rows && !member) {
                rc = rows_append(rows, &found[f]);
            } else {
                cbm_cypher_result_free(&found[f]);
            }
        }
        if (rc == 0 && member) {
            rc = drop_overriders(c, types, from, member, ended, rows);
        }
        if (rc != 0) {
            return -1;
        }
    }
    return 0;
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

/* The declarations of method below the types that already override it. */
static int collect_deeper_overrides(const xref_conn_t *c, names_t *overriders, const char *method,
                                    cbm_neo4j_xref_t *out) {
    int direct = overriders->count;
    if (direct == 0) {
        return 0;
    }
    names_t members = {0};
    int rc = collect_subtypes(c, overriders, NULL, NULL, NULL);
    for (int i = direct; i < overriders->count && rc == 0; i++) {
        rc = names_add(&members, overriders->items[i], method);
    }
    if (rc == 0 && members.count > 0) {
        cbm_cypher_result_t r;
        rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &members, 0, " " XREF_ROWS("c.fqn"),
                      &r);
        rc = rc == 0 ? rows_append(&out->overrides, &r) : rc;
    }
    out->partial = out->partial || overriders->full || members.full;
    names_free(&members);
    return rc;
}

/* Collect, for names[at] and every later name of the same member (or, like it,
 * of no member), the names their uses go by. One walk for all of them: a short
 * name such as `getId` has a definition in many types. */
static int collect_names(const xref_conn_t *c, const char *const *names, int count, int at,
                         names_t *used, names_t *used_types, cbm_neo4j_xref_t *out) {
    const char *member = member_of(names[at]);
    names_t types = {0};
    names_t ended = {0};
    int rc = 0;
    for (int i = at; i < count && rc == 0; i++) {
        if (!cbm_neo4j_xref_is_full_name(names[i]) || !same_member(member, member_of(names[i]))) {
            continue;
        }
        size_t n = member ? (size_t)(member_of(names[i]) - 1 - names[i]) : strlen(names[i]);
        char *type = malloc(n + 1);
        if (!type) {
            rc = -1;
            break;
        }
        memcpy(type, names[i], n);
        type[n] = '\0';
        rc = names_add(&types, type, NULL);
        free(type);
        /* `Outer.DTO` is spelled as a constant and may be a type. */
        bool type_too = !member || isupper((unsigned char)*member);
        rc = rc == 0 && type_too ? names_add(used_types, names[i], NULL) : rc;
    }
    bool method = member && !isupper((unsigned char)*member);
    cbm_cypher_result_t redeclared = {0}; /* a constant that hides another: no override */
    if (rc == 0) {
        rc = collect_subtypes(c, &types, member, &ended,
                              !member  ? &out->subtypes
                              : method ? &out->overrides
                                       : &redeclared);
    }
    cbm_cypher_result_free(&redeclared);
    for (int t = 0; t < types.count && member && rc == 0; t++) {
        rc = names_add(used, types.items[t], member);
    }
    if (rc == 0 && method) {
        rc = collect_deeper_overrides(c, &ended, member, out);
    }
    out->partial = out->partial || types.full;
    names_free(&types);
    names_free(&ended);
    return rc;
}

/* ── Chains ─────────────────────────────────────────────────────── */

/* One member of one type, and where it leads. */
typedef struct {
    const char *key;  /* `com.lib.A#getB()`, owned by the table's names */
    names_t at;       /* the types to look in: A, then its parents, ... */
    names_t leads_to; /* type_fqn of the member */
    bool found;
} step_t;

typedef struct {
    names_t keys;
    step_t *items; /* one per key */
    int capacity;
    CBMHashTable *by_key; /* key -> index + 1 */
    int resolved;         /* the steps before it are looked up */
} steps_t;

static void steps_free(steps_t *s) {
    for (int i = 0; i < s->keys.count; i++) {
        names_free(&s->items[i].at);
        names_free(&s->items[i].leads_to);
    }
    free(s->items);
    names_free(&s->keys);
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
    if (s->keys.count == s->capacity) {
        int capacity = s->capacity ? s->capacity * 2 : 64;
        step_t *items = realloc(s->items, (size_t)capacity * sizeof(*items));
        if (!items) {
            free(key);
            return -1;
        }
        s->items = items;
        s->capacity = capacity;
    }
    int at = s->keys.count;
    if (names_take(&s->keys, key) != 0) {
        return -1;
    }
    if (s->keys.count == at) {
        return 0; /* XREF_MAX_NAMES */
    }
    memset(&s->items[at], 0, sizeof(s->items[at]));
    s->items[at].key = s->keys.items[at];
    (void)cbm_ht_set(s->by_key, s->keys.items[at], (void *)(uintptr_t)(at + 1));
    return names_add(&s->items[at].at, type, NULL);
}

/* The field a getter reads, `b` for `getB()` and `isB()`: Lombok writes the
 * getter, so only the field has a node. False when the member is no getter. */
static bool field_of_getter(const char *member, char *out, size_t size) {
    size_t skip = strncmp(member, "get", 3) == 0 ? 3 : strncmp(member, "is", 2) == 0 ? 2 : 0;
    size_t n = strcspn(member, "(");
    if (skip == 0 || member[n] != '(' || n <= skip || n - skip >= size ||
        !isupper((unsigned char)member[skip])) {
        return false;
    }
    (void)snprintf(out, size, "%.*s", (int)(n - skip), member + skip);
    out[0] = (char)tolower((unsigned char)out[0]);
    return true;
}

enum { XREF_NAME_BUF = 256 };

/* The types to look in for step, and the names its member can have there: the
 * member's own first, then the field of a getter. */
static bool step_name(const step_t *step, int which, char *out, size_t size) {
    const char *member = strchr(step->key, XREF_STEP) + 1;
    if (which == 0) {
        (void)snprintf(out, size, "%.*s", (int)strcspn(member, "("), member);
        return true;
    }
    return field_of_getter(member, out, size);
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

/* Take the declarations found in r (fqn, one type_fqn) into the steps. */
static int steps_take_found(steps_t *s, int from, const cbm_cypher_result_t *r) {
    CBMHashTable *first = first_rows(r);
    int rc = first ? 0 : -1;
    for (int i = from; i < s->keys.count && rc == 0; i++) {
        step_t *step = &s->items[i];
        char name[XREF_NAME_BUF];
        for (int which = 0; which < 2 && !step->found && rc == 0; which++) {
            if (!step_name(step, which, name, sizeof(name))) {
                break;
            }
            for (int t = 0; t < step->at.count && rc == 0; t++) {
                char *fqn = text_of(step->at.items[t], ".", name);
                size_t row = fqn ? (size_t)(uintptr_t)cbm_ht_get(first, fqn) : 0;
                rc = fqn ? 0 : -1;
                step->found = step->found || row > 0;
                for (; row > 0 && (int)row <= r->row_count && rc == 0 &&
                       strcmp(r->rows[row - 1][0], fqn) == 0;
                     row++) {
                    const char *type = r->rows[row - 1][1];
                    rc = type && type[0] ? names_take(&step->leads_to, text_of(type, "", "")) : 0;
                }
                free(fqn);
            }
        }
    }
    cbm_ht_free(first);
    return rc;
}

/* For the steps still open, go from each type to its parents. */
static int steps_climb(const xref_conn_t *c, steps_t *s, int from, names_t *types) {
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
    for (int i = from; i < s->keys.count && rc == 0; i++) {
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

/* Look up the steps added since the last call: in their type, else in its
 * parents. `Codes.CARD.OPEN` is a chain too, by its spelling: a CARD that turns
 * out to be a nested type leads to itself. */
static int steps_resolve(const xref_conn_t *c, steps_t *s) {
    int from = s->resolved;
    int rc = 0;
    for (int level = 0; level < XREF_MAX_LEVELS && rc == 0; level++) {
        names_t names = {0};
        names_t types = {0};
        for (int i = from; i < s->keys.count && rc == 0; i++) {
            const step_t *step = &s->items[i];
            char name[XREF_NAME_BUF];
            for (int t = 0; t < step->at.count && !step->found && rc == 0; t++) {
                rc = names_add(&types, step->at.items[t], NULL);
                for (int which = 0; which < 2 && rc == 0; which++) {
                    rc = step_name(step, which, name, sizeof(name))
                             ? names_add(&names, step->at.items[t], name)
                             : rc;
                }
            }
        }
        s->keys.full = s->keys.full || names.full || types.full;
        bool done = types.count == 0;
        cbm_cypher_result_t r = {0};
        if (rc == 0 && !done) {
            rc = xref_run(c, "MATCH (c:CbmNode) WHERE c.fqn IN ", &names, 0,
                          " " XREF_PUBLISHED
                          "UNWIND CASE WHEN c.label IN ['Class', 'Interface', 'Enum'] "
                          "THEN [c.fqn] ELSE coalesce(c.type_fqn, ['']) END AS type "
                          "RETURN DISTINCT c.fqn AS fqn, type ORDER BY fqn, type",
                          &r);
            rc = rc == 0 ? steps_take_found(s, from, &r) : rc;
            rc = rc == 0 ? steps_climb(c, s, from, &types) : rc;
        }
        cbm_cypher_result_free(&r);
        names_free(&names);
        names_free(&types);
        if (done) {
            break;
        }
    }
    s->resolved = s->keys.count;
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
    *partial = *partial || s.keys.full;
    steps_free(&s);
    return rc;
}

static void chains_free(chain_t *chains, int count) {
    for (int i = 0; chains && i < count; i++) {
        names_free(&chains[i].types);
    }
    free(chains);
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
    for (int i = 0; i < count && rc == 0; i++) {
        text[i] = found.rows[i][0];
    }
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
    names_t used = {0};
    names_t used_types = {0};
    int rc = 0;
    for (int i = 0; i < count && rc == 0; i++) {
        bool done = !cbm_neo4j_xref_is_full_name(names[i]);
        for (int k = 0; k < i && !done; k++) {
            done = cbm_neo4j_xref_is_full_name(names[k]) &&
                   same_member(member_of(names[k]), member_of(names[i]));
        }
        rc = done ? 0 : collect_names(&c, names, count, i, &used, &used_types, out);
    }
    if (rc == 0) {
        rc = collect_rows(&c, &used, XREF_LOOKUP("ext_calls"), &used_types,
                          XREF_TYPE_USES("ext_calls"), &out->callers);
    }
    if (rc == 0) {
        rc = collect_rows(&c, &used, XREF_LOOKUP("ext_uses"), &used_types,
                          XREF_TYPE_USES("ext_uses"), &out->uses);
    }
    if (rc == 0 && used.count > 0) {
        rc = collect_chained(&c, &used, true, &out->callers, &out->partial);
    }
    if (rc == 0 && used.count > 0) {
        rc = collect_chained(&c, &used, false, &out->uses, &out->partial);
    }
    out->partial = out->partial || used.full || used_types.full || out->callers.truncated ||
                   out->uses.truncated;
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
