/*
 * java_lsp.c — Pure-C Java semantic resolver.
 *
 * Reverse-engineered from JLS §6 (Names) / §15 (Expressions) and the
 * resolution shape used by Eclipse JDT-LS + java-language-server (which both
 * lean on javac via com.sun.source). The aim: ≥90% parity with what those
 * servers expose for textDocument/definition + textDocument/references at
 * call sites — *without* JVM/javac dependencies.
 *
 * Big picture:
 *   - Tree-sitter parses Java into an AST.
 *   - We populate a CBMTypeRegistry from this file's CBMDefinitions plus a
 *     hand-curated stdlib (java.lang.*, java.util.*, java.io.*, ...).
 *   - We walk the AST once, building a JLS-style scope chain (fields →
 *     params → locals → blocks). For every method_invocation,
 *     object_creation_expression, and field_access we call java_eval_expr_type
 *     on the receiver and look up the call by name + arity in the registry.
 *   - Best-overload resolution prefers exact arg count; ties broken by type
 *     compatibility (cbm_registry_lookup_method_by_types). Ambiguity ⇒
 *     "lsp_unresolved" diagnostic so downstream knows to drop the edge.
 *   - Inheritance + interface chains are walked exactly the way JLS §8.4.8.4
 *     specifies: most-specific override first, then walk supers.
 *
 * Confidence policy (consumed by lsp_resolve.h with CBM_LSP_CONFIDENCE_FLOOR
 * = 0.6):
 *   - 0.95 — direct method call (callee unambiguous, receiver type known)
 *   - 0.92 — static method via classname / static import
 *   - 0.90 — inherited method (matched up the super-chain)
 *   - 0.85 — interface dispatch (sole impl) / generic type substitution
 *   - 0.80 — receiver type came from a phpdoc-style fallback (not used here)
 *   - 0.0  — diagnostic (won't be promoted to an edge)
 */

#include "java_lsp.h"
#include "lsp_work.h"
#include "../helpers.h"

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define JAVA_LSP_MAX_EVAL_DEPTH 32
#define JAVA_LSP_MAX_STMT_DEPTH 256
#define JAVA_LSP_MAX_WALK_DEPTH 512
#define JAVA_LSP_MAX_INHERIT_HOPS 32
#define JAVA_LSP_MAX_OVERLOADS 64
#define JAVA_LSP_BUF 1024

/* Forward declarations ─────────────────────────────────────────────── */

static void java_resolve_calls_in_node(JavaLSPContext *ctx, TSNode node);
static void java_note_header(JavaLSPContext *ctx, TSNode decl);
static void java_note_type_variables(JavaLSPContext *ctx, TSNode decl);
static const char *java_bound_of(JavaLSPContext *ctx, const char *type);
static void java_process_class_decl(JavaLSPContext *ctx, TSNode node);
static void process_method_decl(JavaLSPContext *ctx, TSNode node, const char *class_qn,
                                const char *super_qn);
static void process_constructor_decl(JavaLSPContext *ctx, TSNode node, const char *class_qn,
                                     const char *super_qn);
static void process_field_decl(JavaLSPContext *ctx, TSNode node);
static void process_local_var_decl(JavaLSPContext *ctx, TSNode node);
static void process_enhanced_for(JavaLSPContext *ctx, TSNode node);
static void process_block(JavaLSPContext *ctx, TSNode node);
static void java_emit_resolved(JavaLSPContext *ctx, const char *callee_qn, const char *strategy,
                               float confidence);
static void java_emit_unresolved(JavaLSPContext *ctx, const char *expr_text, const char *reason);
static const CBMType *eval_method_invocation(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_object_creation(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_field_access(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_array_access(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_cast(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_ternary(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_binary(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_unary(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_lambda(JavaLSPContext *ctx, TSNode node);
static const CBMType *eval_method_reference(JavaLSPContext *ctx, TSNode node);
static const CBMType *resolve_identifier_type(JavaLSPContext *ctx, const char *name);
static const CBMType *resolve_member_type(JavaLSPContext *ctx, const CBMType *recv_type,
                                          const char *member_name);
static void resolve_method_call(JavaLSPContext *ctx, TSNode call);
static void register_local_func_or_type_from_file(JavaLSPContext *ctx, CBMTypeRegistry *reg,
                                                  CBMFileResult *result);
static const char *strip_generics(CBMArena *a, const char *type_text);
static const char *unwrap_array_text(CBMArena *a, const char *type_text, int *out_array_dim);
static char *java_node_text(JavaLSPContext *ctx, TSNode node);
static bool is_node_kind(TSNode node, const char *kind);
static TSNode child_by_kind(TSNode parent, const char *kind);
static const CBMType *box_primitive(CBMArena *a, const char *prim);
static int count_call_args(TSNode call_node);
static const CBMType *propagate_template(CBMArena *a, const char *recv_qn, const char *method_name,
                                         const CBMType *const *recv_targs, int recv_targ_count,
                                         const CBMType *return_t);
static bool method_implies_lambda_args(const char *recv_qn, const char *method_name,
                                       const CBMType *const *targs, int targ_count, int *out_arity,
                                       const CBMType **out_param0, const CBMType **out_param1);
static void resolve_method_reference(JavaLSPContext *ctx, TSNode mref,
                                     const CBMRegisteredFunc *outer_resolved, int arg_index,
                                     const CBMType *recv_type);
static bool is_map_like(const char *qn);

/* ── Built-in primitive table ─────────────────────────────────────── */

/* Common Java packages we try as fallback when an unqualified type can't
 * be resolved via java.lang / parent_class / module_qn. Order matters —
 * more-popular packages first to keep the first-match heuristic accurate. */
static const char *JAVA_FALLBACK_PACKAGES[] = {
    "java.util",
    "java.util.function",
    "java.util.stream",
    "java.util.concurrent",
    "java.util.concurrent.atomic",
    "java.util.concurrent.locks",
    "java.io",
    "java.nio.file",
    "java.time",
    "java.util.regex",
    "java.net",
    NULL,
};

static const char *JAVA_PRIMITIVES[] = {"boolean", "byte",  "char",   "short", "int",
                                        "long",    "float", "double", "void",  NULL};

static const char *JAVA_BOXED[] = {"java.lang.Boolean",   "java.lang.Byte",
                                   "java.lang.Character", "java.lang.Short",
                                   "java.lang.Integer",   "java.lang.Long",
                                   "java.lang.Float",     "java.lang.Double",
                                   "java.lang.Void",      NULL};

static bool is_java_primitive(const char *name) {
    if (!name)
        return false;
    for (int i = 0; JAVA_PRIMITIVES[i]; i++) {
        if (strcmp(name, JAVA_PRIMITIVES[i]) == 0)
            return true;
    }
    return false;
}

/* Auto-imported java.lang single-type names. The JLS §7.5.5 says all classes
 * in java.lang are imported on demand into every compilation unit. */
static const char *JAVA_LANG_TYPES[] = {"Object",
                                        "String",
                                        "StringBuilder",
                                        "StringBuffer",
                                        "CharSequence",
                                        "Boolean",
                                        "Byte",
                                        "Character",
                                        "Short",
                                        "Integer",
                                        "Long",
                                        "Float",
                                        "Double",
                                        "Number",
                                        "Math",
                                        "System",
                                        "Thread",
                                        "Runnable",
                                        "Iterable",
                                        "Comparable",
                                        "Cloneable",
                                        "Class",
                                        "ClassLoader",
                                        "Throwable",
                                        "Exception",
                                        "Error",
                                        "RuntimeException",
                                        "NullPointerException",
                                        "IllegalArgumentException",
                                        "IllegalStateException",
                                        "IndexOutOfBoundsException",
                                        "ArrayIndexOutOfBoundsException",
                                        "ArithmeticException",
                                        "ClassCastException",
                                        "ClassNotFoundException",
                                        "NumberFormatException",
                                        "UnsupportedOperationException",
                                        "Enum",
                                        "Record",
                                        "AutoCloseable",
                                        "Process",
                                        "ProcessBuilder",
                                        "StackTraceElement",
                                        "Override",
                                        "Deprecated",
                                        "SuppressWarnings",
                                        "FunctionalInterface",
                                        "Void",
                                        NULL};

/* ── Helpers ──────────────────────────────────────────────────────── */

static char *java_node_text(JavaLSPContext *ctx, TSNode node) {
    return cbm_node_text(ctx->arena, node, ctx->source);
}

static bool is_node_kind(TSNode node, const char *kind) {
    if (ts_node_is_null(node))
        return false;
    return strcmp(ts_node_type(node), kind) == 0;
}

static TSNode child_by_kind(TSNode parent, const char *kind) {
    if (ts_node_is_null(parent))
        return parent;
    uint32_t n = ts_node_named_child_count(parent);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(parent, i);
        if (strcmp(ts_node_type(c), kind) == 0)
            return c;
    }
    TSNode null_node;
    memset(&null_node, 0, sizeof(null_node));
    return null_node;
}

static int count_call_args(TSNode call_node) {
    if (ts_node_is_null(call_node))
        return 0;
    TSNode args = ts_node_child_by_field_name(call_node, "arguments", 9);
    if (ts_node_is_null(args))
        return 0;
    return (int)ts_node_named_child_count(args);
}

/* Strip generic parameters from a type text (List<String> → List). */
static const char *strip_generics(CBMArena *a, const char *type_text) {
    if (!type_text)
        return NULL;
    const char *lt = strchr(type_text, '<');
    if (!lt)
        return type_text;
    return cbm_arena_strndup(a, type_text, (size_t)(lt - type_text));
}

/* Strip array suffix (`int[]` → `int`, `String[][]` → `String`, dim=2). */
static const char *unwrap_array_text(CBMArena *a, const char *type_text, int *out_dim) {
    if (out_dim)
        *out_dim = 0;
    if (!type_text)
        return NULL;
    size_t n = strlen(type_text);
    int dim = 0;
    while (n >= 2 && type_text[n - 1] == ']' && type_text[n - 2] == '[') {
        n -= 2;
        dim++;
    }
    if (out_dim)
        *out_dim = dim;
    if (dim == 0)
        return type_text;
    return cbm_arena_strndup(a, type_text, n);
}

/* Map primitive name → boxed wrapper QN. */
static const CBMType *box_primitive(CBMArena *a, const char *prim) {
    if (!prim)
        return cbm_type_unknown();
    static const char *map[][2] = {
        {"boolean", "java.lang.Boolean"}, {"byte", "java.lang.Byte"},
        {"char", "java.lang.Character"},  {"short", "java.lang.Short"},
        {"int", "java.lang.Integer"},     {"long", "java.lang.Long"},
        {"float", "java.lang.Float"},     {"double", "java.lang.Double"},
        {"void", "java.lang.Void"},
    };
    for (size_t i = 0; i < sizeof(map) / sizeof(map[0]); i++) {
        if (strcmp(prim, map[i][0]) == 0)
            return cbm_type_named(a, map[i][1]);
    }
    return cbm_type_unknown();
}

/* ── Initialization ───────────────────────────────────────────────── */

void java_lsp_init(JavaLSPContext *ctx, CBMArena *arena, const char *source, int source_len,
                   const CBMTypeRegistry *registry, const char *package_name, const char *module_qn,
                   CBMResolvedCallArray *out) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->arena = arena;
    ctx->source = source;
    ctx->source_len = source_len;
    ctx->registry = registry;
    ctx->package_name = package_name ? package_name : "";
    ctx->module_qn = module_qn ? module_qn : "";
    ctx->resolved_calls = out;
    ctx->current_scope = cbm_scope_push(arena, NULL);

    const char *dbg = getenv("CBM_LSP_DEBUG");
    ctx->debug = (dbg && dbg[0]);
}

void java_lsp_add_import(JavaLSPContext *ctx, const char *local_name, const char *target_qn,
                         int kind) {
    if (!ctx || !local_name || !target_qn)
        return;
    if (ctx->import_count >= ctx->import_cap) {
        int new_cap = ctx->import_cap == 0 ? 16 : ctx->import_cap * 2;
        const char **new_names =
            (const char **)cbm_arena_alloc(ctx->arena, (size_t)new_cap * sizeof(*new_names));
        const char **new_qns =
            (const char **)cbm_arena_alloc(ctx->arena, (size_t)new_cap * sizeof(*new_qns));
        int *new_kinds = (int *)cbm_arena_alloc(ctx->arena, (size_t)new_cap * sizeof(*new_kinds));
        if (!new_names || !new_qns || !new_kinds)
            return;
        if (ctx->import_count > 0) {
            memcpy(new_names, ctx->import_local_names,
                   (size_t)ctx->import_count * sizeof(*new_names));
            memcpy(new_qns, ctx->import_target_qns, (size_t)ctx->import_count * sizeof(*new_qns));
            memcpy(new_kinds, ctx->import_kinds, (size_t)ctx->import_count * sizeof(*new_kinds));
        }
        ctx->import_local_names = new_names;
        ctx->import_target_qns = new_qns;
        ctx->import_kinds = new_kinds;
        ctx->import_cap = new_cap;
    }
    ctx->import_local_names[ctx->import_count] = cbm_arena_strdup(ctx->arena, local_name);
    ctx->import_target_qns[ctx->import_count] = cbm_arena_strdup(ctx->arena, target_qn);
    ctx->import_kinds[ctx->import_count] = kind;
    ctx->import_count++;
}

/* The imports with this local name, in table order (lsp_name_rows.h): a scan per
 * use made a file of thousands of imports quadratic. */
static int java_import_first(JavaLSPContext *ctx, const char *name) {
    return cbm_name_rows_first(&ctx->import_rows, ctx->arena, ctx->import_local_names,
                               ctx->import_count, name);
}

static int java_import_next(const JavaLSPContext *ctx, const char *name, int row) {
    return cbm_name_rows_next(&ctx->import_rows, ctx->import_local_names, ctx->import_count, name,
                              row);
}

static void push_enclosing_class(JavaLSPContext *ctx, const char *class_qn) {
    if (ctx->enclosing_class_depth >= ctx->enclosing_class_cap) {
        int new_cap = ctx->enclosing_class_cap == 0 ? 8 : ctx->enclosing_class_cap * 2;
        const char **arr =
            (const char **)cbm_arena_alloc(ctx->arena, (size_t)new_cap * sizeof(*arr));
        if (!arr)
            return;
        if (ctx->enclosing_class_depth > 0) {
            memcpy(arr, ctx->enclosing_class_stack,
                   (size_t)ctx->enclosing_class_depth * sizeof(*arr));
        }
        ctx->enclosing_class_stack = arr;
        ctx->enclosing_class_cap = new_cap;
    }
    ctx->enclosing_class_stack[ctx->enclosing_class_depth++] = class_qn;
}

static void pop_enclosing_class(JavaLSPContext *ctx) {
    if (ctx->enclosing_class_depth > 0)
        ctx->enclosing_class_depth--;
}

/* ── Type-AST → CBMType ───────────────────────────────────────────── */

static const CBMType *parse_type_arguments(JavaLSPContext *ctx, TSNode targs_node);

const CBMType *java_parse_type_node(JavaLSPContext *ctx, TSNode node) {
    if (ts_node_is_null(node))
        return cbm_type_unknown();
    const char *kind = ts_node_type(node);

    /* primitives + void */
    if (strcmp(kind, "void_type") == 0)
        return cbm_type_builtin(ctx->arena, "void");
    if (strcmp(kind, "boolean_type") == 0)
        return cbm_type_builtin(ctx->arena, "boolean");
    if (strcmp(kind, "integral_type") == 0 || strcmp(kind, "floating_point_type") == 0) {
        char *txt = java_node_text(ctx, node);
        return cbm_type_builtin(ctx->arena, txt ? txt : "int");
    }

    /* type_identifier — bare name. Look up via resolver, then fallback. */
    if (strcmp(kind, "type_identifier") == 0) {
        char *name = java_node_text(ctx, node);
        if (!name)
            return cbm_type_unknown();
        const char *qn = java_resolve_type_name(ctx, name);
        if (qn)
            return cbm_type_named(ctx->arena, qn);
        /* Could still be a type variable inside a generic method/class. */
        return cbm_type_named(ctx->arena, name);
    }

    /* scoped_type_identifier — Outer.Inner or pkg.Type. */
    if (strcmp(kind, "scoped_type_identifier") == 0) {
        char *full = java_node_text(ctx, node);
        if (!full)
            return cbm_type_unknown();
        /* Try treating the whole text as already-qualified. */
        if (cbm_registry_lookup_type(ctx->registry, full)) {
            return cbm_type_named(ctx->arena, full);
        }
        /* Otherwise resolve the head segment and append the rest. */
        char *dot = strchr(full, '.');
        if (dot) {
            char *head = cbm_arena_strndup(ctx->arena, full, (size_t)(dot - full));
            const char *head_qn = java_resolve_type_name(ctx, head);
            if (head_qn) {
                return cbm_type_named(ctx->arena,
                                      cbm_arena_sprintf(ctx->arena, "%s%s", head_qn, dot));
            }
        }
        return cbm_type_named(ctx->arena, full);
    }

    /* generic_type — List<String>, Map<K, V>, Function<T, R> etc.
     * Capture ALL template args, not just the first — Map.get's return-type
     * substitution depends on having both K and V available. */
    if (strcmp(kind, "generic_type") == 0) {
        TSNode raw = ts_node_named_child(node, 0);
        TSNode targs =
            ts_node_named_child_count(node) > 1 ? ts_node_named_child(node, 1) : (TSNode){0};
        const CBMType *base = java_parse_type_node(ctx, raw);
        const char *base_qn = NULL;
        if (base && base->kind == CBM_TYPE_NAMED)
            base_qn = base->data.named.qualified_name;
        if (!base_qn)
            return base;
        /* Collect every type argument (K, V, R, ...). */
        int arg_count = 0;
        const CBMType *arg_buf[16];
        if (!ts_node_is_null(targs) && strcmp(ts_node_type(targs), "type_arguments") == 0) {
            uint32_t tn = ts_node_named_child_count(targs);
            for (uint32_t ti = 0; ti < tn && arg_count < 16; ti++) {
                arg_buf[arg_count++] = java_parse_type_node(ctx, ts_node_named_child(targs, ti));
            }
        }
        if (arg_count == 0) {
            arg_buf[arg_count++] = cbm_type_unknown();
        }
        const CBMType **args =
            (const CBMType **)cbm_arena_alloc(ctx->arena, (size_t)(arg_count + 1) * sizeof(*args));
        for (int i = 0; i < arg_count; i++)
            args[i] = arg_buf[i];
        args[arg_count] = NULL;
        return cbm_type_template(ctx->arena, base_qn, args, arg_count);
    }

    /* array_type — T[] (modeled as slice for our purposes). */
    if (strcmp(kind, "array_type") == 0) {
        TSNode elem = ts_node_child_by_field_name(node, "element", 7);
        if (ts_node_is_null(elem) && ts_node_named_child_count(node) > 0) {
            elem = ts_node_named_child(node, 0);
        }
        return cbm_type_slice(ctx->arena, java_parse_type_node(ctx, elem));
    }

    /* type_parameter → identifier inside; treat as a TYPE_PARAM. */
    if (strcmp(kind, "type_parameter") == 0) {
        TSNode name_node = ts_node_named_child(node, 0);
        char *name = ts_node_is_null(name_node) ? NULL : java_node_text(ctx, name_node);
        if (name)
            return cbm_type_type_param(ctx->arena, name);
        return cbm_type_unknown();
    }

    /* wildcard `?` and `? extends T` collapse to UNKNOWN/upper bound. */
    if (strcmp(kind, "wildcard") == 0) {
        uint32_t n = ts_node_named_child_count(node);
        if (n > 0)
            return java_parse_type_node(ctx, ts_node_named_child(node, n - 1));
        return cbm_type_unknown();
    }

    /* Last resort: emit the raw text as a NAMED type. */
    char *txt = java_node_text(ctx, node);
    if (!txt)
        return cbm_type_unknown();
    return cbm_type_named(ctx->arena, txt);
}

static const CBMType *parse_type_arguments(JavaLSPContext *ctx, TSNode targs_node) {
    if (ts_node_is_null(targs_node))
        return NULL;
    if (strcmp(ts_node_type(targs_node), "type_arguments") != 0)
        return NULL;
    if (ts_node_named_child_count(targs_node) == 0)
        return NULL;
    return java_parse_type_node(ctx, ts_node_named_child(targs_node, 0));
}

/* ── Type-name resolution (JLS §6.5) ──────────────────────────────── */

/* A type declared in the project: the cross registrar and the own-file pass
 * stamp namespace_qn on every project type; the JDK seed leaves it NULL. */
static bool java_is_project_type(const CBMRegisteredType *rt) {
    return rt && rt->namespace_qn && rt->namespace_qn[0];
}

/* A QN of this project: it starts with the module QN's first segment. */
static bool java_is_path_qn(const JavaLSPContext *ctx, const char *qn) {
    const char *mod = ctx->module_qn;
    if (!mod || !mod[0]) {
        return false;
    }
    size_t n = strcspn(mod, ".");
    return strncmp(qn, mod, n) == 0 && (qn[n] == '.' || qn[n] == '\0');
}

/* The full name the file's own `import com.acme.b.B;` spells for `B`. NULL
 * when no single-type import names it. */
static const char *java_import_spelled(JavaLSPContext *ctx, const char *name) {
    for (int i = java_import_first(ctx, name); i >= 0; i = java_import_next(ctx, name, i)) {
        const char *target = ctx->import_target_qns[i];
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_TYPE && target &&
            !java_is_path_qn(ctx, target)) {
            return target;
        }
    }
    return NULL;
}

/* False when the import statement names another type than rt. The pipeline's
 * import map holds a project node for every import it can match in part, so a
 * library's `com.lib.dto.Task` arrives as the project's own
 * `com.acme.dto.Task`; the declared package tells the two apart. */
static bool java_import_names_type(const JavaLSPContext *ctx, const char *spelled,
                                   const CBMRegisteredType *rt) {
    if (!spelled || !java_is_project_type(rt) || java_is_path_qn(ctx, rt->namespace_qn)) {
        return true; /* nothing to compare: the package is not known */
    }
    size_t n = strlen(rt->namespace_qn);
    return strncmp(spelled, rt->namespace_qn, n) == 0 && spelled[n] == '.';
}

static bool java_package_is_external(JavaLSPContext *ctx, const CBMTypeRegistry *base,
                                     const char *prefix);

/* Where the first type starts in a dotted Java name (9 in `com.acme.Order.of`),
 * by its capital. 0 when it has no package or no type. */
static size_t java_type_offset(const char *qn) {
    for (const char *p = qn; (p = strchr(p, '.')) != NULL; p++) {
        if (isupper((unsigned char)p[1])) {
            return (size_t)(p + 1 - qn);
        }
    }
    return 0;
}

static bool java_is_jdk_name(const char *qn) {
    return strncmp(qn, "java.", strlen("java.")) == 0 ||
           strncmp(qn, "javax.", strlen("javax.")) == 0;
}

/* A type's simple name (`StateTaskDto`), not a constant, a type variable or a
 * dotted name. */
static bool java_is_type_spelling(const char *name) {
    size_t n = strlen(name);
    bool lower = false;
    for (size_t i = 0; i < n; i++) {
        if (name[i] == '.') {
            return false;
        }
        lower = lower || islower((unsigned char)name[i]);
    }
    return n > 2 && isupper((unsigned char)name[0]) && lower;
}

/* `import com.lib.dto.*;` names no type, but a type the project does not
 * declare must come from such an import. The library type `name` of the first
 * on-demand import of a library package: with two of them the file does not say
 * which, only that it is no project type (java_emit_twins keeps the others).
 * The JDK's packages do not count, their types are seeded. Cross-file runs
 * only: they know every package of the project. */
static const char *java_on_demand_library_type(JavaLSPContext *ctx, const char *name) {
    const CBMTypeRegistry *base = ctx->registry ? ctx->registry->fallback : NULL;
    if (!base || !java_is_type_spelling(name)) {
        return NULL;
    }
    for (int i = 0; i < ctx->import_count; i++) {
        const char *target = ctx->import_target_qns[i];
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_ON_DEMAND && target &&
            !java_is_jdk_name(target) &&
            java_package_is_external(ctx, base, cbm_arena_sprintf(ctx->arena, "%s.", target))) {
            return cbm_arena_sprintf(ctx->arena, "%s.%s", target, name);
        }
    }
    return NULL;
}

/* Whether the file can name the project type t by its simple name: it is in
 * the file's package or in one the file imports on demand. */
static bool java_type_is_in_scope(const JavaLSPContext *ctx, const CBMRegisteredType *t) {
    if (!java_is_project_type(t) || java_is_path_qn(ctx, t->namespace_qn) ||
        (ctx->package_name && strcmp(ctx->package_name, t->namespace_qn) == 0)) {
        return true;
    }
    for (int i = 0; i < ctx->import_count; i++) {
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_ON_DEMAND && ctx->import_target_qns[i] &&
            strcmp(ctx->import_target_qns[i], t->namespace_qn) == 0) {
            return true;
        }
    }
    return false;
}

/* The registry QN of an imported project type. Project types are registered
 * under the path-derived QN ("<project>.src.main.java.com.acme.b.B"), but an
 * import reaches the resolver either as Java text ("com.acme.b.B", from the
 * AST) or as the defining FILE's node QN ("<project>...b.B.java.__file__",
 * from the pipeline's import map). Neither named a registered type, so every
 * method call on `new B()` or a `B`-typed value from another package went
 * unresolved (the same-package case worked through module_qn).
 *   file form: the type is <directory of the file>.<short name>;
 *   Java form: the one type whose QN ends with "." + the import text.
 * NULL when nothing (or more than one type) matches, or the import already is
 * a registry QN: the caller then keeps the import text as before. Walks only
 * the types sharing the short name (indexed). */
static const char *java_import_registry_qn(JavaLSPContext *ctx, const char *import_qn,
                                           const char *short_name) {
    if (!ctx->registry || !import_qn || !short_name ||
        cbm_registry_lookup_type(ctx->registry, import_qn)) {
        return NULL;
    }
    static const char file_suffix[] = ".__file__";
    size_t il = strlen(import_qn);
    size_t fl = sizeof(file_suffix) - 1;
    if (il > fl && strcmp(import_qn + il - fl, file_suffix) == 0) {
        /* "<dir>.<Stem>.java.__file__" -> "<dir>.<short_name>" */
        size_t end = il - fl;
        int dots = 0;
        while (end > 0 && dots < 2) {
            end--;
            if (import_qn[end] == '.') {
                dots++;
            }
        }
        if (dots == 2 && end > 0) {
            const char *cand =
                cbm_arena_sprintf(ctx->arena, "%.*s.%s", (int)end, import_qn, short_name);
            const CBMRegisteredType *t =
                cand ? cbm_registry_lookup_type(ctx->registry, cand) : NULL;
            if (t && t->qualified_name) {
                return t->qualified_name;
            }
        }
        return NULL;
    }
    const char *found = NULL;
    int matches = 0;
    CBMTypeShortIter it;
    cbm_registry_types_by_short_name_chain(ctx->registry, short_name, &it);
    int ti;
    while ((ti = cbm_type_short_iter_next(&it)) >= 0 && matches < 2) {
        const CBMRegisteredType *t = &it.reg->types[ti];
        const char *q = t->qualified_name;
        if (!q || t->alias_of) {
            continue;
        }
        size_t ql = strlen(q);
        if (ql > il && q[ql - il - 1] == '.' && strcmp(q + ql - il, import_qn) == 0) {
            if (!found || strcmp(found, q) != 0) {
                found = q;
                matches++;
            }
        }
    }
    return matches == 1 ? found : NULL;
}

const char *java_resolve_type_name(JavaLSPContext *ctx, const char *name) {
    if (!name || !ctx)
        return NULL;

    /* 0. Inside a nested class, prefer enclosing-class qualification:
     * `Outer.Inner` is reachable as `Inner` from inside `Outer`. */
    for (int i = ctx->enclosing_class_depth - 1; i >= 0; i--) {
        const char *outer = ctx->enclosing_class_stack[i];
        if (!outer)
            continue;
        char buf[JAVA_LSP_BUF];
        int n = snprintf(buf, sizeof(buf), "%s.%s", outer, name);
        if (n > 0 && (size_t)n < sizeof(buf)) {
            if (cbm_registry_lookup_type(ctx->registry, buf)) {
                return cbm_arena_strdup(ctx->arena, buf);
            }
        }
    }

    /* 1. Same package — registry types whose QN ends with .name. */
    if (ctx->module_qn && ctx->module_qn[0]) {
        char buf[JAVA_LSP_BUF];
        int n = snprintf(buf, sizeof(buf), "%s.%s", ctx->module_qn, name);
        if (n > 0 && (size_t)n < sizeof(buf)) {
            if (cbm_registry_lookup_type(ctx->registry, buf)) {
                return cbm_arena_strdup(ctx->arena, buf);
            }
        }
    }

    /* 2. Single-type imports. The same name can be recorded twice (the
     * pipeline's import map and the AST scan): prefer any entry that maps to
     * a registered type of the package the import statement names, else the
     * statement's own text, else the first entry's, as before. */
    {
        int first = -1;
        const char *spelled = java_import_spelled(ctx, name);
        for (int i = java_import_first(ctx, name); i >= 0; i = java_import_next(ctx, name, i)) {
            if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_TYPE)
                continue;
            if (first < 0)
                first = i;
            const char *target = ctx->import_target_qns[i];
            const CBMRegisteredType *rt =
                ctx->registry ? cbm_registry_lookup_type(ctx->registry, target) : NULL;
            if (rt) {
                if (java_import_names_type(ctx, spelled, rt))
                    return target;
                continue;
            }
            const char *mapped = java_import_registry_qn(ctx, target, name);
            if (mapped && java_import_names_type(ctx, spelled,
                                                 cbm_registry_lookup_type(ctx->registry, mapped))) {
                /* memoize: later lookups in this file skip the mapping */
                ctx->import_target_qns[i] = mapped;
                return mapped;
            }
        }
        if (first >= 0)
            return spelled ? spelled : ctx->import_target_qns[first];
    }

    /* 3. Java package prefix. A type of the own package shadows every
     * on-demand import, java.lang's included (JLS 6.4.1). */
    if (ctx->package_name && ctx->package_name[0]) {
        char buf[JAVA_LSP_BUF];
        int n = snprintf(buf, sizeof(buf), "%s.%s", ctx->package_name, name);
        if (n > 0 && (size_t)n < sizeof(buf)) {
            if (cbm_registry_lookup_type(ctx->registry, buf)) {
                return cbm_arena_strdup(ctx->arena, buf);
            }
        }
    }

    /* 4. java.lang auto-import. Try registered first, then the conventional QN. */
    for (int i = 0; JAVA_LANG_TYPES[i]; i++) {
        if (strcmp(JAVA_LANG_TYPES[i], name) == 0) {
            char buf[JAVA_LSP_BUF];
            int n = snprintf(buf, sizeof(buf), "java.lang.%s", name);
            if (n > 0 && (size_t)n < sizeof(buf)) {
                return cbm_arena_strdup(ctx->arena, buf);
            }
        }
    }

    /* 5. On-demand imports. */
    for (int i = 0; i < ctx->import_count; i++) {
        if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_ON_DEMAND)
            continue;
        char buf[JAVA_LSP_BUF];
        int n = snprintf(buf, sizeof(buf), "%s.%s", ctx->import_target_qns[i], name);
        if (n > 0 && (size_t)n < sizeof(buf)) {
            if (cbm_registry_lookup_type(ctx->registry, buf)) {
                return cbm_arena_strdup(ctx->arena, buf);
            }
        }
    }

    /* Exact already-qualified name. */
    if (cbm_registry_lookup_type(ctx->registry, name)) {
        return cbm_arena_strdup(ctx->arena, name);
    }

    /* Cross-file sole-definer fallback. A same-package static call
     * `Util.square()` references class `Util` whose graph QN embeds the
     * defining file's path ("<project>.Util.Util"), which the caller's
     * module_qn ("<project>.Main") can't reconstruct — and the fixture has no
     * import to pin it.  When the project-wide registry holds EXACTLY ONE type
     * with this short name, resolve to it.  Bounded to a single candidate so an
     * ambiguous name (>1 type) stays unresolved — sound, mirroring the
     * registry's "unique_name" strategy.  Only fires after all qualified
     * lookups miss, so it never overrides a more specific match. */
    const char *library_qn = java_on_demand_library_type(ctx, name);
    if (ctx->registry && ctx->registry->types) {
        const char *only_qn = NULL;
        bool in_scope = true;
        int matches = 0;
        /* The registry's own types of this short name: by name once it is indexed
         * (cbm_registry_index_types_into), else every type, as before. */
        CBMTypeShortIter named;
        cbm_registry_types_by_short_name(ctx->registry, name, &named);
        for (int i = -1; matches < 2 && (i = cbm_type_short_iter_next(&named)) >= 0;) {
            CBM_LSP_WORK(1);
            const CBMRegisteredType *t = &ctx->registry->types[i];
            if (!t->qualified_name || !t->short_name || t->alias_of) {
                continue;
            }
            if (strcmp(t->short_name, name) == 0) {
                only_qn = t->qualified_name;
                in_scope = java_type_is_in_scope(ctx, t);
                matches++;
            }
        }
        /* A type of another package, not imported, cannot be meant when a
         * library package is imported on demand. */
        if (matches == 1 && only_qn && (in_scope || !library_qn)) {
            return cbm_arena_strdup(ctx->arena, only_qn);
        }
    }

    return library_qn;
}

/* ── Expression-type evaluation ───────────────────────────────────── */

const CBMType *java_eval_expr_type(JavaLSPContext *ctx, TSNode node) {
    if (ts_node_is_null(node))
        return cbm_type_unknown();
    if (ctx->eval_depth >= JAVA_LSP_MAX_EVAL_DEPTH)
        return cbm_type_unknown();
    ctx->eval_depth++;
    const CBMType *result = cbm_type_unknown();
    const char *kind = ts_node_type(node);

    if (strcmp(kind, "parenthesized_expression") == 0) {
        if (ts_node_named_child_count(node) > 0) {
            result = java_eval_expr_type(ctx, ts_node_named_child(node, 0));
        }
        goto out;
    }

    /* Literals */
    if (strcmp(kind, "decimal_integer_literal") == 0 || strcmp(kind, "hex_integer_literal") == 0 ||
        strcmp(kind, "binary_integer_literal") == 0 || strcmp(kind, "octal_integer_literal") == 0) {
        char *txt = java_node_text(ctx, node);
        if (txt) {
            size_t len = strlen(txt);
            if (len > 0 && (txt[len - 1] == 'l' || txt[len - 1] == 'L')) {
                result = cbm_type_builtin(ctx->arena, "long");
                goto out;
            }
        }
        result = cbm_type_builtin(ctx->arena, "int");
        goto out;
    }
    if (strcmp(kind, "decimal_floating_point_literal") == 0 ||
        strcmp(kind, "hex_floating_point_literal") == 0) {
        char *txt = java_node_text(ctx, node);
        if (txt) {
            size_t len = strlen(txt);
            if (len > 0 && (txt[len - 1] == 'f' || txt[len - 1] == 'F')) {
                result = cbm_type_builtin(ctx->arena, "float");
                goto out;
            }
        }
        result = cbm_type_builtin(ctx->arena, "double");
        goto out;
    }
    if (strcmp(kind, "true") == 0 || strcmp(kind, "false") == 0) {
        result = cbm_type_builtin(ctx->arena, "boolean");
        goto out;
    }
    if (strcmp(kind, "character_literal") == 0) {
        result = cbm_type_builtin(ctx->arena, "char");
        goto out;
    }
    if (strcmp(kind, "string_literal") == 0 || strcmp(kind, "string_fragment") == 0) {
        result = cbm_type_named(ctx->arena, "java.lang.String");
        goto out;
    }
    if (strcmp(kind, "null_literal") == 0) {
        /* `null` could be assigned to any reference type — leave UNKNOWN
         * and let context recover. */
        result = cbm_type_unknown();
        goto out;
    }

    /* `this` — current class. */
    if (strcmp(kind, "this") == 0) {
        if (ctx->enclosing_class_qn) {
            result = cbm_type_named(ctx->arena, ctx->enclosing_class_qn);
        }
        goto out;
    }

    /* `super` — superclass. */
    if (strcmp(kind, "super") == 0) {
        if (ctx->enclosing_super_qn) {
            result = cbm_type_named(ctx->arena, ctx->enclosing_super_qn);
        } else {
            result = cbm_type_named(ctx->arena, "java.lang.Object");
        }
        goto out;
    }

    /* Identifier — local var → field → import → type. */
    if (strcmp(kind, "identifier") == 0) {
        char *name = java_node_text(ctx, node);
        if (name)
            result = resolve_identifier_type(ctx, name);
        goto out;
    }

    /* Class literal: `Foo.class` is `Class<Foo>`. */
    if (strcmp(kind, "class_literal") == 0) {
        result = cbm_type_named(ctx->arena, "java.lang.Class");
        goto out;
    }

    /* Field access. */
    if (strcmp(kind, "field_access") == 0) {
        result = eval_field_access(ctx, node);
        goto out;
    }

    /* Method invocation. */
    if (strcmp(kind, "method_invocation") == 0) {
        result = eval_method_invocation(ctx, node);
        goto out;
    }

    /* Object creation: `new Foo()`. */
    if (strcmp(kind, "object_creation_expression") == 0) {
        result = eval_object_creation(ctx, node);
        goto out;
    }

    /* `new int[10]` style. */
    if (strcmp(kind, "array_creation_expression") == 0) {
        TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
        const CBMType *elem = java_parse_type_node(ctx, type_node);
        result = cbm_type_slice(ctx->arena, elem);
        goto out;
    }

    /* Cast — `(T)x`. */
    if (strcmp(kind, "cast_expression") == 0) {
        result = eval_cast(ctx, node);
        goto out;
    }

    /* Ternary — narrow to the common type or LHS. */
    if (strcmp(kind, "ternary_expression") == 0) {
        result = eval_ternary(ctx, node);
        goto out;
    }

    /* Binary ops — JLS §15.18. String concat with + emits java.lang.String;
     * numeric ops emit the wider numeric type. */
    if (strcmp(kind, "binary_expression") == 0) {
        result = eval_binary(ctx, node);
        goto out;
    }

    /* Unary — most preserve operand type; ! → boolean. */
    if (strcmp(kind, "unary_expression") == 0 || strcmp(kind, "update_expression") == 0) {
        result = eval_unary(ctx, node);
        goto out;
    }

    /* Array access — element type. */
    if (strcmp(kind, "array_access") == 0) {
        result = eval_array_access(ctx, node);
        goto out;
    }

    /* instanceof returns boolean. */
    if (strcmp(kind, "instanceof_expression") == 0) {
        result = cbm_type_builtin(ctx->arena, "boolean");
        goto out;
    }

    /* Assignment expression — type of RHS. */
    if (strcmp(kind, "assignment_expression") == 0) {
        TSNode rhs = ts_node_child_by_field_name(node, "right", 5);
        if (!ts_node_is_null(rhs))
            result = java_eval_expr_type(ctx, rhs);
        goto out;
    }

    /* Lambda */
    if (strcmp(kind, "lambda_expression") == 0) {
        result = eval_lambda(ctx, node);
        goto out;
    }

    /* Method reference: ClassName::method or instance::method. */
    if (strcmp(kind, "method_reference") == 0) {
        result = eval_method_reference(ctx, node);
        goto out;
    }

    /* Switch expression — collapse to first arm's type. */
    if (strcmp(kind, "switch_expression") == 0) {
        uint32_t n = ts_node_named_child_count(node);
        for (uint32_t i = 0; i < n; i++) {
            TSNode c = ts_node_named_child(node, i);
            if (strcmp(ts_node_type(c), "switch_block") == 0) {
                uint32_t bn = ts_node_named_child_count(c);
                for (uint32_t j = 0; j < bn; j++) {
                    TSNode arm = ts_node_named_child(c, j);
                    if (strcmp(ts_node_type(arm), "switch_rule") == 0) {
                        if (ts_node_named_child_count(arm) > 0) {
                            TSNode body =
                                ts_node_named_child(arm, ts_node_named_child_count(arm) - 1);
                            result = java_eval_expr_type(ctx, body);
                            goto out;
                        }
                    }
                }
            }
        }
        goto out;
    }

out:
    ctx->eval_depth--;
    return result ? result : cbm_type_unknown();
}

/* Resolve identifier to a type.
 * Order: local scope → fields of enclosing class (walking outer classes) →
 * import (single static) → type alias (single class import) → on-demand
 * static → fall back to UNKNOWN. */
static const CBMType *resolve_identifier_type(JavaLSPContext *ctx, const char *name) {
    if (!name)
        return cbm_type_unknown();

    /* Scope chain. */
    const CBMType *t = cbm_scope_lookup(ctx->current_scope, name);
    if (t && !cbm_type_is_unknown(t))
        return t;

    /* Enclosing-class fields, walking super chain. */
    if (ctx->enclosing_class_qn) {
        const CBMType *ft = java_lookup_field_type(ctx, ctx->enclosing_class_qn, name);
        if (ft && !cbm_type_is_unknown(ft))
            return ft;
    }
    /* Outer classes. */
    for (int i = ctx->enclosing_class_depth - 2; i >= 0; i--) {
        const char *outer = ctx->enclosing_class_stack[i];
        if (!outer)
            continue;
        const CBMType *ft = java_lookup_field_type(ctx, outer, name);
        if (ft && !cbm_type_is_unknown(ft))
            return ft;
    }

    /* Static imports — could be a static field. */
    for (int i = java_import_first(ctx, name); i >= 0; i = java_import_next(ctx, name, i)) {
        if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_STATIC)
            continue;
        if (strcmp(ctx->import_local_names[i], name) == 0) {
            /* The target QN is e.g. `java.lang.System.out` — we don't have
             * a registered type for that; signal via the QN. */
            const char *target = ctx->import_target_qns[i];
            const char *last_dot = strrchr(target, '.');
            if (last_dot) {
                char *cls = cbm_arena_strndup(ctx->arena, target, (size_t)(last_dot - target));
                const CBMType *ft = java_lookup_field_type(ctx, cls, name);
                if (ft && !cbm_type_is_unknown(ft))
                    return ft;
            }
            return cbm_type_unknown();
        }
    }

    /* Type name? Treat the identifier as a class reference. */
    const char *type_qn = java_resolve_type_name(ctx, name);
    if (type_qn)
        return cbm_type_named(ctx->arena, type_qn);

    return cbm_type_unknown();
}

/* The registration of the type a full Java name spells; a nested type
 * (`com.acme.Order.Builder`) is registered as `com.acme.Builder`. */
static const CBMRegisteredType *java_declared_type(JavaLSPContext *ctx, const char *full) {
    const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, full);
    size_t type = java_type_offset(full);
    const char *last = strrchr(full, '.');
    if (rt || type == 0 || last + 1 == full + type) {
        return rt;
    }
    return cbm_registry_lookup_type(
        ctx->registry, cbm_arena_sprintf(ctx->arena, "%.*s%s", (int)type, full, last + 1));
}

/* The type a dotted name spells in an expression: `com.lib.util.Commons`, or
 * `Outer.Inner` of a library's Outer. NULL when the name reaches a value: its
 * head is a variable, or it goes on with a field or a constant. Cross-file runs
 * only, as for every library type. */
static const char *java_type_of_access(JavaLSPContext *ctx, TSNode node) {
    char *text = ctx->registry && ctx->registry->fallback ? java_node_text(ctx, node) : NULL;
    if (!text) {
        return NULL;
    }
    for (const char *p = text; *p; p++) {
        if (!isalnum((unsigned char)*p) && *p != '_' && *p != '.') {
            return NULL;
        }
    }
    const char *head = cbm_arena_strndup(ctx->arena, text, strcspn(text, "."));
    bool full = islower((unsigned char)text[0]) != 0;
    size_t type = full ? java_type_offset(text) : 0;
    if (full ? type == 0 || !cbm_type_is_unknown(resolve_identifier_type(ctx, head))
             : cbm_scope_contains(ctx->current_scope, head)) {
        return NULL;
    }
    /* Past the first type only nested types may follow. */
    for (const char *p = strchr(text + type, '.'); p; p = strchr(p + 1, '.')) {
        if (!java_is_type_spelling(cbm_arena_strndup(ctx->arena, p + 1, strcspn(p + 1, ".")))) {
            return NULL;
        }
    }
    const char *name = text;
    if (!full) {
        const char *outer = java_resolve_type_name(ctx, head);
        if (!outer) {
            return NULL;
        }
        name = cbm_arena_sprintf(ctx->arena, "%s%s", outer, text + strlen(head));
        if (cbm_registry_lookup_type(ctx->registry, outer) && !java_declared_type(ctx, name)) {
            return NULL; /* a constant of a type that is known */
        }
    }
    const CBMRegisteredType *rt = java_declared_type(ctx, name);
    return rt ? rt->qualified_name : name;
}

/* Evaluate `obj.field` — dispatch on receiver type. */
static const CBMType *eval_field_access(JavaLSPContext *ctx, TSNode node) {
    TSNode obj = ts_node_child_by_field_name(node, "object", 6);
    TSNode field = ts_node_child_by_field_name(node, "field", 5);
    if (ts_node_is_null(field))
        return cbm_type_unknown();
    char *fname = java_node_text(ctx, field);
    if (!fname)
        return cbm_type_unknown();

    /* Special-case: System.out, System.err — common static fields. */
    if (!ts_node_is_null(obj) && strcmp(ts_node_type(obj), "identifier") == 0) {
        char *oname = java_node_text(ctx, obj);
        if (oname && strcmp(oname, "System") == 0) {
            if (strcmp(fname, "out") == 0 || strcmp(fname, "err") == 0) {
                return cbm_type_named(ctx->arena, "java.io.PrintStream");
            }
            if (strcmp(fname, "in") == 0) {
                return cbm_type_named(ctx->arena, "java.io.InputStream");
            }
        }
    }

    /* Special-case: `length` on array types is `int`. */
    const CBMType *recv = ts_node_is_null(obj) ? cbm_type_unknown() : java_eval_expr_type(ctx, obj);
    if (recv && recv->kind == CBM_TYPE_SLICE && strcmp(fname, "length") == 0) {
        return cbm_type_builtin(ctx->arena, "int");
    }

    /* For `this.field`, try the scope chain first — process_field_decl
     * binds class fields into the enclosing scope, which has accurate type
     * info even when the registered class lacks field metadata. */
    if (!ts_node_is_null(obj) && strcmp(ts_node_type(obj), "this") == 0) {
        const CBMType *scope_t = cbm_scope_lookup(ctx->current_scope, fname);
        if (scope_t && !cbm_type_is_unknown(scope_t))
            return scope_t;
    }

    const CBMType *res = resolve_member_type(ctx, recv, fname);
    if (res && !cbm_type_is_unknown(res))
        return res;

    /* Last resort: if receiver is `this` or an unresolved identifier, fall
     * back to scope chain by name. */
    if (!ts_node_is_null(obj)) {
        const CBMType *scope_t = cbm_scope_lookup(ctx->current_scope, fname);
        if (scope_t && !cbm_type_is_unknown(scope_t))
            return scope_t;
    }
    const char *type_qn = java_type_of_access(ctx, node);
    return type_qn ? cbm_type_named(ctx->arena, type_qn) : cbm_type_unknown();
}

/* Lookup a field's type on a class, walking the parent chain. */
const CBMType *java_lookup_field_type(JavaLSPContext *ctx, const char *class_qn,
                                      const char *field_name) {
    if (!class_qn || !field_name)
        return cbm_type_unknown();
    const char *cur = class_qn;
    for (int hops = 0; hops < JAVA_LSP_MAX_INHERIT_HOPS && cur; hops++) {
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, cur);
        if (!rt)
            break;
        if (rt->field_names && rt->field_types) {
            for (int i = 0; rt->field_names[i]; i++) {
                if (strcmp(rt->field_names[i], field_name) == 0) {
                    return rt->field_types[i];
                }
            }
        }
        if (rt->embedded_types && rt->embedded_types[0]) {
            cur = rt->embedded_types[0];
        } else {
            cur = NULL;
        }
    }
    return cbm_type_unknown();
}

/* Resolve `recv.member` for non-method member access. */
static const CBMType *resolve_member_type(JavaLSPContext *ctx, const CBMType *recv,
                                          const char *member_name) {
    if (!recv || !member_name)
        return cbm_type_unknown();
    const CBMType *base = recv;
    if (base->kind == CBM_TYPE_TEMPLATE)
        base = NULL; /* fall through to QN */
    const char *recv_qn = NULL;
    if (recv->kind == CBM_TYPE_NAMED)
        recv_qn = recv->data.named.qualified_name;
    else if (recv->kind == CBM_TYPE_TEMPLATE)
        recv_qn = recv->data.template_type.template_name;
    if (!recv_qn)
        return cbm_type_unknown();
    return java_lookup_field_type(ctx, recv_qn, member_name);
}

/* ── Method lookup ────────────────────────────────────────────────── */

const CBMRegisteredFunc *java_lookup_method(JavaLSPContext *ctx, const char *class_qn,
                                            const char *method_name, int arg_count) {
    if (!class_qn || !method_name)
        return NULL;
    const char *cur = class_qn;
    const CBMRegisteredFunc *fallback = NULL;
    for (int hops = 0; hops < JAVA_LSP_MAX_INHERIT_HOPS && cur; hops++) {
        /* Try arg-count-aware lookup first. */
        const CBMRegisteredFunc *m =
            cbm_registry_lookup_method_by_args(ctx->registry, cur, method_name, arg_count);
        if (m)
            return m;
        /* Otherwise capture any name match as fallback. */
        if (!fallback) {
            fallback = cbm_registry_lookup_method(ctx->registry, cur, method_name);
        }
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, cur);
        if (!rt)
            break;
        if (rt->embedded_types && rt->embedded_types[0]) {
            cur = rt->embedded_types[0];
        } else {
            cur = NULL;
        }
    }
    return fallback;
}

/* ── Method-invocation evaluation ─────────────────────────────────── */

static const CBMType *java_return_type_of(const CBMRegisteredFunc *f) {
    if (!f || !f->signature)
        return cbm_type_unknown();
    if (f->signature->kind != CBM_TYPE_FUNC)
        return cbm_type_unknown();
    const CBMType *const *rets = f->signature->data.func.return_types;
    if (!rets || !rets[0])
        return cbm_type_unknown();
    return rets[0];
}

/* Well-known generic-type substitution table.
 *
 * For container/wrapper types whose stdlib registration uses
 * java.lang.Object as the return type (because the registry doesn't model
 * Java type variables natively), this helper rewrites the return to the
 * appropriate template argument when the receiver carries one. This is
 * exactly the substitution the JLS §15.12 erasure rules perform.
 *
 * Mapping (one entry per (type, method) pair):
 *   List/Set/Iterator/Optional/Stream/Iterable/Collection/...    .get/.next/... → T0
 *   Map/HashMap/TreeMap/LinkedHashMap/ConcurrentHashMap/...      .get/.put/...  → T1 (V)
 *   Map.Entry                                                    .getValue       → T1
 *   Map.Entry                                                    .getKey         → T0
 *   Function<T,R>.apply / BiFunction<T,U,R>.apply                                → R (last arg)
 *
 * Returns the substituted type, or `fallback` if the receiver isn't a
 * recognized parametric container. */
static bool is_value_typed_container(const char *qn) {
    static const char *known[] = {
        "java.util.List",          "java.util.ArrayList",
        "java.util.LinkedList",    "java.util.Vector",
        "java.util.Stack",         "java.util.Set",
        "java.util.HashSet",       "java.util.TreeSet",
        "java.util.LinkedHashSet", "java.util.Collection",
        "java.lang.Iterable",      "java.util.Iterator",
        "java.util.ListIterator",  "java.util.Optional",
        "java.util.stream.Stream", "java.util.Queue",
        "java.util.Deque",         "java.util.ArrayDeque",
        "java.util.PriorityQueue", NULL,
    };
    for (int i = 0; known[i]; i++) {
        if (strcmp(known[i], qn) == 0)
            return true;
    }
    return false;
}

static bool is_map_like(const char *qn) {
    static const char *known[] = {
        "java.util.Map",
        "java.util.HashMap",
        "java.util.TreeMap",
        "java.util.LinkedHashMap",
        "java.util.concurrent.ConcurrentHashMap",
        "java.util.concurrent.ConcurrentMap",
        NULL,
    };
    for (int i = 0; known[i]; i++) {
        if (strcmp(known[i], qn) == 0)
            return true;
    }
    return false;
}

static const CBMType *substitute_generic_return(JavaLSPContext *ctx, const char *recv_qn,
                                                const char *method_name,
                                                const CBMType *const *arg_arr, int targ_count,
                                                const CBMType *fallback) {
    (void)ctx;
    if (!recv_qn || !method_name || !arg_arr || targ_count <= 0)
        return fallback;
    if (!fallback)
        return fallback;
    /* Only rewrite Object returns. */
    if (fallback->kind != CBM_TYPE_NAMED)
        return fallback;
    if (strcmp(fallback->data.named.qualified_name, "java.lang.Object") != 0)
        return fallback;

    if (is_value_typed_container(recv_qn)) {
        /* For Iterator.next() and List.get/etc. — the element type is T0. */
        if (strcmp(method_name, "get") == 0 || strcmp(method_name, "set") == 0 ||
            strcmp(method_name, "remove") == 0 || strcmp(method_name, "next") == 0 ||
            strcmp(method_name, "peek") == 0 || strcmp(method_name, "poll") == 0 ||
            strcmp(method_name, "element") == 0 || strcmp(method_name, "first") == 0 ||
            strcmp(method_name, "last") == 0 || strcmp(method_name, "getFirst") == 0 ||
            strcmp(method_name, "getLast") == 0 || strcmp(method_name, "removeFirst") == 0 ||
            strcmp(method_name, "removeLast") == 0 || strcmp(method_name, "orElse") == 0 ||
            strcmp(method_name, "orElseGet") == 0 || strcmp(method_name, "orElseThrow") == 0 ||
            strcmp(method_name, "findFirst") == 0 || strcmp(method_name, "findAny") == 0 ||
            strcmp(method_name, "min") == 0 || strcmp(method_name, "max") == 0 ||
            strcmp(method_name, "reduce") == 0) {
            return arg_arr[0] ? arg_arr[0] : fallback;
        }
    }
    if (is_map_like(recv_qn) && targ_count >= 2) {
        if (strcmp(method_name, "get") == 0 || strcmp(method_name, "put") == 0 ||
            strcmp(method_name, "remove") == 0 || strcmp(method_name, "getOrDefault") == 0 ||
            strcmp(method_name, "putIfAbsent") == 0 ||
            strcmp(method_name, "computeIfAbsent") == 0 || strcmp(method_name, "compute") == 0 ||
            strcmp(method_name, "merge") == 0) {
            return arg_arr[1] ? arg_arr[1] : fallback;
        }
    }
    if (strcmp(recv_qn, "java.util.Map.Entry") == 0 && targ_count >= 2) {
        if (strcmp(method_name, "getValue") == 0 || strcmp(method_name, "setValue") == 0) {
            return arg_arr[1] ? arg_arr[1] : fallback;
        }
        if (strcmp(method_name, "getKey") == 0) {
            return arg_arr[0] ? arg_arr[0] : fallback;
        }
    }
    /* Function/BiFunction.apply returns R (last template arg). */
    if ((strcmp(recv_qn, "java.util.function.Function") == 0 ||
         strcmp(recv_qn, "java.util.function.BiFunction") == 0) &&
        strcmp(method_name, "apply") == 0) {
        return arg_arr[targ_count - 1] ? arg_arr[targ_count - 1] : fallback;
    }
    if (strcmp(recv_qn, "java.util.function.Supplier") == 0 && strcmp(method_name, "get") == 0) {
        return arg_arr[0] ? arg_arr[0] : fallback;
    }
    return fallback;
}

static const CBMType *eval_method_invocation(JavaLSPContext *ctx, TSNode node) {
    TSNode obj = ts_node_child_by_field_name(node, "object", 6);
    TSNode name_node = ts_node_child_by_field_name(node, "name", 4);
    if (ts_node_is_null(name_node))
        return cbm_type_unknown();
    char *mname = java_node_text(ctx, name_node);
    if (!mname)
        return cbm_type_unknown();
    int arity = count_call_args(node);

    /* No receiver: `foo()` — method is on enclosing class or static import. */
    if (ts_node_is_null(obj)) {
        if (ctx->enclosing_class_qn) {
            const CBMRegisteredFunc *f =
                java_lookup_method(ctx, ctx->enclosing_class_qn, mname, arity);
            if (f)
                return java_return_type_of(f);
        }
        for (int i = java_import_first(ctx, mname); i >= 0; i = java_import_next(ctx, mname, i)) {
            if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_STATIC)
                continue;
            if (strcmp(ctx->import_local_names[i], mname) != 0)
                continue;
            const char *target = ctx->import_target_qns[i];
            const char *last_dot = strrchr(target, '.');
            if (!last_dot)
                continue;
            char *cls = cbm_arena_strndup(ctx->arena, target, (size_t)(last_dot - target));
            const CBMRegisteredFunc *f = java_lookup_method(ctx, cls, mname, arity);
            if (f)
                return java_return_type_of(f);
        }
        return cbm_type_unknown();
    }

    /* `super.method()` */
    if (strcmp(ts_node_type(obj), "super") == 0) {
        const char *super_qn =
            ctx->enclosing_super_qn ? ctx->enclosing_super_qn : "java.lang.Object";
        const CBMRegisteredFunc *f = java_lookup_method(ctx, super_qn, mname, arity);
        if (f)
            return java_return_type_of(f);
        return cbm_type_unknown();
    }

    /* Static call: `ClassName.method()` where obj is an identifier matching a
     * known type. */
    if (strcmp(ts_node_type(obj), "identifier") == 0) {
        char *oname = java_node_text(ctx, obj);
        if (oname) {
            const char *cls_qn = java_resolve_type_name(ctx, oname);
            if (cls_qn) {
                /* Only treat as static if there's no local var of that name. */
                if (cbm_type_is_unknown(cbm_scope_lookup(ctx->current_scope, oname))) {
                    const CBMRegisteredFunc *f = java_lookup_method(ctx, cls_qn, mname, arity);
                    if (f)
                        return java_return_type_of(f);
                }
            }
        }
    }

    /* Instance call. */
    const CBMType *recv = java_eval_expr_type(ctx, obj);
    const CBMType *base = recv;
    if (base && base->kind == CBM_TYPE_TEMPLATE) {
        const char *base_qn = base->data.template_type.template_name;
        if (base_qn) {
            const CBMRegisteredFunc *f = java_lookup_method(ctx, base_qn, mname, arity);
            if (f) {
                const CBMType *ret = java_return_type_of(f);
                /* Generic substitution + carrier propagation. */
                const CBMType *subst = substitute_generic_return(
                    ctx, base_qn, mname, base->data.template_type.template_args,
                    base->data.template_type.arg_count, ret);
                if (!subst)
                    subst = ret;
                /* Wrap NAMED carriers (Stream, Iterator, Optional, ...) as
                 * TEMPLATE so chained methods retain type-arg context. */
                subst = propagate_template(ctx->arena, base_qn, mname,
                                           base->data.template_type.template_args,
                                           base->data.template_type.arg_count, subst);
                return subst;
            }
        }
    }
    if (base && base->kind == CBM_TYPE_NAMED) {
        const CBMRegisteredFunc *f =
            java_lookup_method(ctx, base->data.named.qualified_name, mname, arity);
        if (f)
            return java_return_type_of(f);
    }
    if (base && base->kind == CBM_TYPE_SLICE) {
        /* No methods on arrays beyond `length` (handled in field_access). */
        return cbm_type_unknown();
    }
    return cbm_type_unknown();
}

/* `new Foo<T>()` */
static const CBMType *eval_object_creation(JavaLSPContext *ctx, TSNode node) {
    TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
    if (ts_node_is_null(type_node)) {
        /* Could be qualified expression form. */
        for (uint32_t i = 0; i < ts_node_named_child_count(node); i++) {
            TSNode c = ts_node_named_child(node, i);
            const char *k = ts_node_type(c);
            if (strcmp(k, "type_identifier") == 0 || strcmp(k, "scoped_type_identifier") == 0 ||
                strcmp(k, "generic_type") == 0) {
                type_node = c;
                break;
            }
        }
    }
    if (ts_node_is_null(type_node))
        return cbm_type_unknown();
    return java_parse_type_node(ctx, type_node);
}

static const CBMType *eval_array_access(JavaLSPContext *ctx, TSNode node) {
    TSNode arr = ts_node_child_by_field_name(node, "array", 5);
    if (ts_node_is_null(arr))
        return cbm_type_unknown();
    const CBMType *t = java_eval_expr_type(ctx, arr);
    if (t && t->kind == CBM_TYPE_SLICE)
        return t->data.slice.elem;
    /* List<T>[i] in Java is illegal — but at runtime we sometimes see
     * Collection.get-style indexing through the array_access node. Stay
     * conservative. */
    return cbm_type_unknown();
}

static const CBMType *eval_cast(JavaLSPContext *ctx, TSNode node) {
    TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
    if (ts_node_is_null(type_node))
        return cbm_type_unknown();
    return java_parse_type_node(ctx, type_node);
}

static const CBMType *eval_ternary(JavaLSPContext *ctx, TSNode node) {
    TSNode then_n = ts_node_child_by_field_name(node, "consequence", 11);
    TSNode else_n = ts_node_child_by_field_name(node, "alternative", 11);
    const CBMType *t = java_eval_expr_type(ctx, then_n);
    if (t && !cbm_type_is_unknown(t))
        return t;
    return java_eval_expr_type(ctx, else_n);
}

static bool is_string_concat(JavaLSPContext *ctx, TSNode node) {
    /* Either operand of type java.lang.String makes the whole expr a String. */
    TSNode lhs = ts_node_child_by_field_name(node, "left", 4);
    TSNode rhs = ts_node_child_by_field_name(node, "right", 5);
    const CBMType *l = java_eval_expr_type(ctx, lhs);
    const CBMType *r = java_eval_expr_type(ctx, rhs);
    if (l && l->kind == CBM_TYPE_NAMED &&
        strcmp(l->data.named.qualified_name, "java.lang.String") == 0)
        return true;
    if (r && r->kind == CBM_TYPE_NAMED &&
        strcmp(r->data.named.qualified_name, "java.lang.String") == 0)
        return true;
    return false;
}

static const CBMType *eval_binary(JavaLSPContext *ctx, TSNode node) {
    /* Determine operator. tree-sitter-java exposes it as a child token. */
    char *op = NULL;
    uint32_t cn = ts_node_child_count(node);
    for (uint32_t i = 0; i < cn; i++) {
        TSNode c = ts_node_child(node, i);
        if (ts_node_is_named(c))
            continue;
        op = java_node_text(ctx, c);
        break;
    }
    /* Fallback when the unnamed-child trick fails (older grammars). */
    if (!op)
        op = "";

    if (strcmp(op, "==") == 0 || strcmp(op, "!=") == 0 || strcmp(op, "<") == 0 ||
        strcmp(op, ">") == 0 || strcmp(op, "<=") == 0 || strcmp(op, ">=") == 0 ||
        strcmp(op, "&&") == 0 || strcmp(op, "||") == 0) {
        return cbm_type_builtin(ctx->arena, "boolean");
    }
    if (strcmp(op, "+") == 0 && is_string_concat(ctx, node)) {
        return cbm_type_named(ctx->arena, "java.lang.String");
    }
    /* Numeric promotion — keep LHS for simplicity. */
    TSNode lhs = ts_node_child_by_field_name(node, "left", 4);
    return java_eval_expr_type(ctx, lhs);
}

static const CBMType *eval_unary(JavaLSPContext *ctx, TSNode node) {
    /* `!x` → boolean; `-x` / `~x` / ++ / -- preserve the operand type. */
    char *op = NULL;
    uint32_t cn = ts_node_child_count(node);
    for (uint32_t i = 0; i < cn; i++) {
        TSNode c = ts_node_child(node, i);
        if (ts_node_is_named(c))
            continue;
        op = java_node_text(ctx, c);
        break;
    }
    if (op && strcmp(op, "!") == 0)
        return cbm_type_builtin(ctx->arena, "boolean");
    TSNode operand = ts_node_child_by_field_name(node, "operand", 7);
    if (ts_node_is_null(operand) && ts_node_named_child_count(node) > 0) {
        operand = ts_node_named_child(node, 0);
    }
    return java_eval_expr_type(ctx, operand);
}

static const CBMType *eval_lambda(JavaLSPContext *ctx, TSNode node) {
    (void)node;
    /* Without a SAM target type, the lambda is functional-interface-typed —
     * we don't attempt to infer the SAM here. Caller drops the edge. */
    return cbm_type_unknown();
}

static const CBMType *eval_method_reference(JavaLSPContext *ctx, TSNode node) {
    /* Same caveat as lambdas; method_reference produces a functional
     * interface. */
    (void)node;
    return cbm_type_unknown();
}

/* ── Statement processing — bind into scope ───────────────────────── */

void java_process_statement(JavaLSPContext *ctx, TSNode node) {
    if (ts_node_is_null(node) || ctx->statement_depth >= JAVA_LSP_MAX_STMT_DEPTH)
        return;
    ctx->statement_depth++;
    const char *kind = ts_node_type(node);

    if (strcmp(kind, "local_variable_declaration") == 0) {
        process_local_var_decl(ctx, node);
    } else if (strcmp(kind, "enhanced_for_statement") == 0) {
        process_enhanced_for(ctx, node);
    } else if (strcmp(kind, "block") == 0) {
        process_block(ctx, node);
    } else if (strcmp(kind, "resource") == 0) {
        /* try-with-resources: `try (BufferedReader br = new ...())`.
         * tree-sitter-java models each resource as a `resource` node with
         * type + name + value fields (or an existing-variable reference). */
        TSNode rtype = ts_node_child_by_field_name(node, "type", 4);
        TSNode rname = ts_node_child_by_field_name(node, "name", 4);
        TSNode rvalue = ts_node_child_by_field_name(node, "value", 5);
        char *rn = ts_node_is_null(rname) ? NULL : java_node_text(ctx, rname);
        if (rn) {
            const CBMType *rt = cbm_type_unknown();
            bool is_var = false;
            if (!ts_node_is_null(rtype) && strcmp(ts_node_type(rtype), "type_identifier") == 0) {
                char *tt = java_node_text(ctx, rtype);
                if (tt && strcmp(tt, "var") == 0)
                    is_var = true;
            }
            if (!is_var && !ts_node_is_null(rtype)) {
                rt = java_parse_type_node(ctx, rtype);
            }
            if ((is_var || cbm_type_is_unknown(rt)) && !ts_node_is_null(rvalue)) {
                rt = java_eval_expr_type(ctx, rvalue);
            }
            cbm_scope_bind(ctx->current_scope, rn, rt ? rt : cbm_type_unknown());
        }
    } else if (strcmp(kind, "catch_clause") == 0) {
        /* catch (Type|Type2 var) { body } — bind var into a fresh scope. */
        TSNode formal = ts_node_child_by_field_name(node, "parameter", 9);
        if (ts_node_is_null(formal)) {
            formal = child_by_kind(node, "catch_formal_parameter");
        }
        if (!ts_node_is_null(formal)) {
            TSNode pname = ts_node_child_by_field_name(formal, "name", 4);
            TSNode ptype = ts_node_child_by_field_name(formal, "type", 4);
            if (ts_node_is_null(ptype))
                ptype = child_by_kind(formal, "catch_type");
            char *pn = ts_node_is_null(pname) ? NULL : java_node_text(ctx, pname);
            if (pn) {
                /* catch_type may be a union_type — pick the first union member. */
                const CBMType *pt = cbm_type_unknown();
                if (!ts_node_is_null(ptype)) {
                    if (strcmp(ts_node_type(ptype), "catch_type") == 0 &&
                        ts_node_named_child_count(ptype) > 0) {
                        pt = java_parse_type_node(ctx, ts_node_named_child(ptype, 0));
                    } else {
                        pt = java_parse_type_node(ctx, ptype);
                    }
                }
                cbm_scope_bind(ctx->current_scope, pn, pt);
            }
        }
    }

    ctx->statement_depth--;
}

static void process_local_var_decl(JavaLSPContext *ctx, TSNode node) {
    TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
    const CBMType *static_type =
        ts_node_is_null(type_node) ? cbm_type_unknown() : java_parse_type_node(ctx, type_node);
    bool is_var =
        !ts_node_is_null(type_node) && strcmp(ts_node_type(type_node), "type_identifier") == 0 && ({
            char *txt = java_node_text(ctx, type_node);
            txt &&strcmp(txt, "var") == 0;
        });

    /* Walk variable_declarator children. */
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(node, i);
        if (strcmp(ts_node_type(c), "variable_declarator") != 0)
            continue;
        TSNode name_node = ts_node_child_by_field_name(c, "name", 4);
        TSNode value_node = ts_node_child_by_field_name(c, "value", 5);
        if (ts_node_is_null(name_node))
            continue;
        char *vname = java_node_text(ctx, name_node);
        if (!vname)
            continue;
        const CBMType *bind_type = static_type;
        if ((is_var || cbm_type_is_unknown(bind_type)) && !ts_node_is_null(value_node)) {
            bind_type = java_eval_expr_type(ctx, value_node);
        }
        cbm_scope_bind(ctx->current_scope, vname, bind_type ? bind_type : cbm_type_unknown());
    }
}

static void process_enhanced_for(JavaLSPContext *ctx, TSNode node) {
    TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
    TSNode name_node = ts_node_child_by_field_name(node, "name", 4);
    TSNode value_node = ts_node_child_by_field_name(node, "value", 5);
    char *vname = ts_node_is_null(name_node) ? NULL : java_node_text(ctx, name_node);
    if (!vname)
        return;

    /* `var x : xs` — explicit-var inference. tree-sitter exposes "var" as a
     * type_identifier whose text is exactly "var". */
    bool is_var = false;
    if (!ts_node_is_null(type_node) && strcmp(ts_node_type(type_node), "type_identifier") == 0) {
        char *tt = java_node_text(ctx, type_node);
        if (tt && strcmp(tt, "var") == 0)
            is_var = true;
    }

    const CBMType *t = (is_var || ts_node_is_null(type_node))
                           ? cbm_type_unknown()
                           : java_parse_type_node(ctx, type_node);

    /* When type is `var` or unparseable, infer from the iterable. */
    if (cbm_type_is_unknown(t) && !ts_node_is_null(value_node)) {
        const CBMType *iter_t = java_eval_expr_type(ctx, value_node);
        if (iter_t && iter_t->kind == CBM_TYPE_SLICE) {
            t = iter_t->data.slice.elem;
        } else if (iter_t && iter_t->kind == CBM_TYPE_TEMPLATE &&
                   iter_t->data.template_type.arg_count > 0 &&
                   iter_t->data.template_type.template_args[0]) {
            t = iter_t->data.template_type.template_args[0];
        }
    }
    cbm_scope_bind(ctx->current_scope, vname, t ? t : cbm_type_unknown());
}

static void process_block(JavaLSPContext *ctx, TSNode node) {
    CBMScope *saved = ctx->current_scope;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved);
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(node, i);
        java_process_statement(ctx, c);
        java_resolve_calls_in_node(ctx, c);
    }
    ctx->current_scope = saved;
}

/* ── Top-level walk ───────────────────────────────────────────────── */

static void process_field_decl(JavaLSPContext *ctx, TSNode node) {
    /* Handled at class-registration time for inner-class scope. Still bind
     * declared variables with initializers so static-init blocks resolve
     * correctly. */
    TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
    const CBMType *static_type =
        ts_node_is_null(type_node) ? cbm_type_unknown() : java_parse_type_node(ctx, type_node);
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(node, i);
        if (strcmp(ts_node_type(c), "variable_declarator") != 0)
            continue;
        TSNode name_node = ts_node_child_by_field_name(c, "name", 4);
        if (ts_node_is_null(name_node))
            continue;
        char *fname = java_node_text(ctx, name_node);
        if (!fname)
            continue;
        cbm_scope_bind(ctx->current_scope, fname, static_type);
    }
}

/* Bind a method's formal parameters into the current scope. */
static void java_bind_params(JavaLSPContext *ctx, TSNode method) {
    TSNode params = ts_node_child_by_field_name(method, "parameters", 10);
    if (ts_node_is_null(params)) {
        return;
    }
    uint32_t n = ts_node_named_child_count(params);
    for (uint32_t i = 0; i < n; i++) {
        TSNode p = ts_node_named_child(params, i);
        const char *pk = ts_node_type(p);
        if (strcmp(pk, "formal_parameter") != 0 && strcmp(pk, "spread_parameter") != 0 &&
            strcmp(pk, "receiver_parameter") != 0) {
            continue;
        }
        TSNode pname = ts_node_child_by_field_name(p, "name", 4);
        TSNode ptype = ts_node_child_by_field_name(p, "type", 4);
        if (strcmp(pk, "spread_parameter") == 0) { /* `T... xs`: a type, a declarator */
            TSNode declarator = child_by_kind(p, "variable_declarator");
            pname = ts_node_is_null(declarator)
                        ? pname
                        : ts_node_child_by_field_name(declarator, "name", 4);
            for (uint32_t k = 0; ts_node_is_null(ptype) && k < ts_node_named_child_count(p); k++) {
                TSNode c = ts_node_named_child(p, k);
                const char *ck = ts_node_type(c);
                if (strcmp(ck, "modifiers") != 0 && strcmp(ck, "variable_declarator") != 0) {
                    ptype = c;
                }
            }
        }
        if (ts_node_is_null(pname))
            continue;
        char *pn = java_node_text(ctx, pname);
        if (!pn)
            continue;
        const CBMType *pt =
            ts_node_is_null(ptype) ? cbm_type_unknown() : java_parse_type_node(ctx, ptype);
        if (strcmp(pk, "spread_parameter") == 0 && pt) {
            pt = cbm_type_slice(ctx->arena, pt);
        }
        cbm_scope_bind(ctx->current_scope, pn, pt);
    }
}

static void process_method_decl(JavaLSPContext *ctx, TSNode node, const char *class_qn,
                                const char *super_qn) {
    /* Compute method QN. */
    TSNode name_node = ts_node_child_by_field_name(node, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *mname = java_node_text(ctx, name_node);
    if (!mname)
        return;
    char *method_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, mname);

    /* Save context. */
    const char *saved_method = ctx->enclosing_method_qn;
    const char *saved_class = ctx->enclosing_class_qn;
    const char *saved_super = ctx->enclosing_super_qn;
    CBMScope *saved_scope = ctx->current_scope;

    ctx->enclosing_method_qn = method_qn;
    ctx->enclosing_class_qn = class_qn;
    ctx->enclosing_super_qn = super_qn;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);

    java_bind_params(ctx, node);
    java_note_type_variables(ctx, node);
    java_note_header(ctx, node);

    /* Bind `this` (only matters indirectly — `this` is a syntactic node, not
     * an identifier). */

    /* Walk method body. */
    TSNode body = ts_node_child_by_field_name(node, "body", 4);
    if (!ts_node_is_null(body)) {
        process_block(ctx, body);
    }

    /* Restore. */
    ctx->current_scope = saved_scope;
    ctx->enclosing_method_qn = saved_method;
    ctx->enclosing_class_qn = saved_class;
    ctx->enclosing_super_qn = saved_super;
}

static void process_constructor_decl(JavaLSPContext *ctx, TSNode node, const char *class_qn,
                                     const char *super_qn) {
    TSNode name_node = ts_node_child_by_field_name(node, "name", 4);
    char *cname = ts_node_is_null(name_node) ? NULL : java_node_text(ctx, name_node);
    /* Constructor QN convention: Class.<init> or Class.ClassShortName. The
     * extractor uses the short class name; mirror that. */
    char *ctor_qn;
    if (cname) {
        ctor_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, cname);
    } else {
        ctor_qn = cbm_arena_sprintf(ctx->arena, "%s.<init>", class_qn);
    }

    const char *saved_method = ctx->enclosing_method_qn;
    const char *saved_class = ctx->enclosing_class_qn;
    const char *saved_super = ctx->enclosing_super_qn;
    CBMScope *saved_scope = ctx->current_scope;

    ctx->enclosing_method_qn = ctor_qn;
    ctx->enclosing_class_qn = class_qn;
    ctx->enclosing_super_qn = super_qn;
    ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);

    java_bind_params(ctx, node);
    java_note_type_variables(ctx, node);
    java_note_header(ctx, node);

    TSNode body = ts_node_child_by_field_name(node, "body", 4);
    if (!ts_node_is_null(body))
        process_block(ctx, body);

    ctx->current_scope = saved_scope;
    ctx->enclosing_method_qn = saved_method;
    ctx->enclosing_class_qn = saved_class;
    ctx->enclosing_super_qn = saved_super;
}

/* Determine the class's super QN from the AST node. */
static const char *class_super_qn(JavaLSPContext *ctx, TSNode class_node) {
    TSNode super_node = ts_node_child_by_field_name(class_node, "superclass", 10);
    if (ts_node_is_null(super_node))
        return NULL;
    /* superclass node has shape `extends T`; T is the named child. */
    TSNode tnode = (TSNode){0};
    if (ts_node_named_child_count(super_node) > 0) {
        tnode = ts_node_named_child(super_node, 0);
    } else {
        tnode = super_node;
    }
    if (ts_node_is_null(tnode))
        return NULL;
    const CBMType *t = java_parse_type_node(ctx, tnode);
    if (t && t->kind == CBM_TYPE_NAMED)
        return t->data.named.qualified_name;
    if (t && t->kind == CBM_TYPE_TEMPLATE)
        return t->data.template_type.template_name;
    return NULL;
}

/* Java enum constants are direct enum_body children, while declarations after
 * the semicolon live in enum_body_declarations.  LSP class processing only
 * wants declarations, so expose the nested container for enums and the normal
 * body for every other type declaration. */
static TSNode java_type_declaration_body(TSNode node) {
    TSNode body = ts_node_child_by_field_name(node, "body", 4);
    if (ts_node_is_null(body) || strcmp(ts_node_type(body), "enum_body") != 0)
        return body;

    uint32_t count = ts_node_named_child_count(body);
    for (uint32_t i = 0; i < count; i++) {
        TSNode child = ts_node_named_child(body, i);
        if (strcmp(ts_node_type(child), "enum_body_declarations") == 0)
            return child;
    }
    return body;
}

/* Code of a class outside its methods: field initializers, initializer blocks
 * and enum constants. It runs with the class, so the class keeps the names it
 * takes from outside the project; edges inside the project come from the
 * textual pass, as before. */
static void java_walk_class_level(JavaLSPContext *ctx, TSNode class_node, const char *class_qn) {
    static const char *const kinds[] = {"field_declaration",
                                        "constant_declaration",
                                        "static_initializer",
                                        "block",
                                        "enum_constant",
                                        "compact_constructor_declaration",
                                        "annotation_type_element_declaration"};
    TSNode raw = ts_node_child_by_field_name(class_node, "body", 4);
    if (ts_node_is_null(raw) || !ctx->registry || !ctx->registry->fallback) {
        return;
    }
    TSNode bodies[] = {raw, java_type_declaration_body(class_node)};
    int body_count = ts_node_eq(bodies[0], bodies[1]) ? 1 : 2;
    const char *saved_method = ctx->enclosing_method_qn;
    bool saved_names = ctx->names_only;
    ctx->enclosing_method_qn = class_qn;
    ctx->names_only = true;
    java_note_type_variables(ctx, class_node);
    java_note_header(ctx, class_node);
    for (int b = 0; b < body_count; b++) {
        uint32_t n = ts_node_named_child_count(bodies[b]);
        for (uint32_t i = 0; i < n; i++) {
            TSNode c = ts_node_named_child(bodies[b], i);
            for (size_t j = 0; j < sizeof(kinds) / sizeof(kinds[0]); j++) {
                if (strcmp(ts_node_type(c), kinds[j]) == 0) {
                    java_resolve_calls_in_node(ctx, c);
                    break;
                }
            }
        }
    }
    ctx->enclosing_method_qn = saved_method;
    ctx->names_only = saved_names;
}

static void java_process_class_decl(JavaLSPContext *ctx, TSNode node) {
    TSNode name_node = ts_node_child_by_field_name(node, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *cname = java_node_text(ctx, name_node);
    if (!cname)
        return;

    /* Class QN. Outer.Inner naming: walk the enclosing-class stack. */
    char *class_qn;
    if (ctx->enclosing_class_qn) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->enclosing_class_qn, cname);
    } else if (ctx->module_qn && ctx->module_qn[0]) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cname);
    } else {
        class_qn = cbm_arena_strdup(ctx->arena, cname);
    }

    const char *super_qn = class_super_qn(ctx, node);
    if (!super_qn)
        super_qn = "java.lang.Object";

    /* Save context. */
    const char *saved_class = ctx->enclosing_class_qn;
    const char *saved_super = ctx->enclosing_super_qn;
    const char *saved_short = ctx->enclosing_class_short;

    push_enclosing_class(ctx, class_qn);
    ctx->enclosing_class_qn = class_qn;
    ctx->enclosing_super_qn = super_qn;
    ctx->enclosing_class_short = cname;

    TSNode body = java_type_declaration_body(node);
    if (!ts_node_is_null(body)) {
        CBMScope *saved_scope = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);

        /* First pass: bind fields so methods see them. */
        uint32_t n = ts_node_named_child_count(body);
        for (uint32_t i = 0; i < n; i++) {
            TSNode c = ts_node_named_child(body, i);
            const char *k = ts_node_type(c);
            if (strcmp(k, "field_declaration") == 0)
                process_field_decl(ctx, c);
        }
        /* Second pass: methods + constructors + nested types. */
        for (uint32_t i = 0; i < n; i++) {
            TSNode c = ts_node_named_child(body, i);
            const char *k = ts_node_type(c);
            if (strcmp(k, "method_declaration") == 0) {
                process_method_decl(ctx, c, class_qn, super_qn);
            } else if (strcmp(k, "constructor_declaration") == 0) {
                process_constructor_decl(ctx, c, class_qn, super_qn);
            } else if (strcmp(k, "class_declaration") == 0 ||
                       strcmp(k, "interface_declaration") == 0 ||
                       strcmp(k, "enum_declaration") == 0 || strcmp(k, "record_declaration") == 0 ||
                       strcmp(k, "annotation_type_declaration") == 0) {
                java_process_class_decl(ctx, c);
            }
        }
        java_walk_class_level(ctx, node, class_qn);

        ctx->current_scope = saved_scope;
    }

    pop_enclosing_class(ctx);
    ctx->enclosing_class_qn = saved_class;
    ctx->enclosing_super_qn = saved_super;
    ctx->enclosing_class_short = saved_short;
}

void java_lsp_process_file(JavaLSPContext *ctx, TSNode root) {
    if (ts_node_is_null(root))
        return;
    /* First scan: package_declaration + imports (already pushed via init). */
    uint32_t n = ts_node_named_child_count(root);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(root, i);
        const char *k = ts_node_type(c);
        if (strcmp(k, "package_declaration") == 0) {
            uint32_t pn = ts_node_named_child_count(c);
            if (pn > 0) {
                TSNode p = ts_node_named_child(c, 0);
                ctx->package_name = java_node_text(ctx, p);
            }
        } else if (strcmp(k, "import_declaration") == 0) {
            /* Flag `static` and on-demand. */
            bool is_static = false;
            bool is_on_demand = false;
            const char *path = NULL;
            uint32_t cn = ts_node_child_count(c);
            for (uint32_t j = 0; j < cn; j++) {
                TSNode cc = ts_node_child(c, j);
                if (!ts_node_is_named(cc)) {
                    char *t = java_node_text(ctx, cc);
                    if (t && strcmp(t, "static") == 0)
                        is_static = true;
                    if (t && strcmp(t, "*") == 0)
                        is_on_demand = true;
                    if (t && strcmp(t, "asterisk") == 0)
                        is_on_demand = true;
                } else {
                    const char *pk = ts_node_type(cc);
                    if (strcmp(pk, "asterisk") == 0)
                        is_on_demand = true;
                    else if (strcmp(pk, "scoped_identifier") == 0 ||
                             strcmp(pk, "identifier") == 0) {
                        path = java_node_text(ctx, cc);
                    }
                }
            }
            if (path) {
                if (is_on_demand) {
                    int kind = is_static ? CBM_JAVA_IMPORT_STATIC_OD : CBM_JAVA_IMPORT_ON_DEMAND;
                    java_lsp_add_import(ctx, "*", path, kind);
                } else if (is_static) {
                    /* Static import: target is fully-qualified — last segment
                     * is the imported member. */
                    const char *last_dot = strrchr(path, '.');
                    const char *local = last_dot ? last_dot + 1 : path;
                    java_lsp_add_import(ctx, local, path, CBM_JAVA_IMPORT_STATIC);
                } else {
                    const char *last_dot = strrchr(path, '.');
                    const char *local = last_dot ? last_dot + 1 : path;
                    java_lsp_add_import(ctx, local, path, CBM_JAVA_IMPORT_TYPE);
                }
            }
        }
    }

    /* Second scan: top-level type declarations. */
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(root, i);
        const char *k = ts_node_type(c);
        if (strcmp(k, "class_declaration") == 0 || strcmp(k, "interface_declaration") == 0 ||
            strcmp(k, "enum_declaration") == 0 || strcmp(k, "record_declaration") == 0 ||
            strcmp(k, "annotation_type_declaration") == 0) {
            java_process_class_decl(ctx, c);
        }
    }
}

/* ── Call-edge resolution ─────────────────────────────────────────── */

/* True when `callee_qn` names a member (or a constructor) of a registered type
 * the project does not declare — a JDK seed type. Such a target has no graph
 * node, and the pipeline must not hand it to a same-named project method. */
static bool java_callee_is_external(const JavaLSPContext *ctx, const char *callee_qn) {
    if (!ctx->registry || !callee_qn)
        return false;
    const CBMRegisteredType *self = cbm_registry_lookup_type(ctx->registry, callee_qn);
    if (self)
        return !java_is_project_type(self);
    const char *dot = strrchr(callee_qn, '.');
    if (!dot || dot == callee_qn)
        return false;
    char owner[JAVA_LSP_BUF];
    size_t n = (size_t)(dot - callee_qn);
    if (n >= sizeof(owner))
        return false;
    memcpy(owner, callee_qn, n);
    owner[n] = '\0';
    const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, owner);
    return rt && !java_is_project_type(rt);
}

/* `T`, `ID`, `SELF`: a type-variable spelling — one or two characters, or
 * capitals, digits and '_' only — that the file imports neither by name nor
 * through its package (`import org.jooq.impl.*;` makes `DSL` a type). A type
 * variable the resolver failed to bind can reach a receiver qualified by some
 * package; it is unknown, not a library type. */
static bool java_is_type_var_spelling(const JavaLSPContext *ctx, const char *pkg, size_t pkg_len,
                                      const char *simple) {
    size_t n = strlen(simple);
    bool caps = n > 0;
    for (size_t i = 0; i < n && caps; i++) {
        caps = isupper((unsigned char)simple[i]) || isdigit((unsigned char)simple[i]) ||
               simple[i] == '_';
    }
    if (!caps && n > 2) {
        return false;
    }
    for (int i = 0; i < ctx->import_count; i++) {
        const char *target = ctx->import_target_qns[i];
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_TYPE && ctx->import_local_names[i] &&
            strcmp(ctx->import_local_names[i], simple) == 0) {
            return false;
        }
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_ON_DEMAND && target &&
            strlen(target) == pkg_len && strncmp(target, pkg, pkg_len) == 0) {
            return false;
        }
    }
    return true;
}

/* Whether the shared registry holds no project type under `prefix`
 * ("org.jooq."), memoised per package. */
static bool java_package_is_external(JavaLSPContext *ctx, const CBMTypeRegistry *base,
                                     const char *prefix) {
    for (int i = 0; i < JAVA_EXT_MEMO; i++) {
        if (ctx->ext_memo_pkg[i] && strcmp(ctx->ext_memo_pkg[i], prefix) == 0) {
            return ctx->ext_memo_val[i];
        }
    }
    CBMArena scratch;
    cbm_arena_init(&scratch);
    CBMQNPrefixIter it;
    bool project = false;
    /* The prefix search reads one layer, and the layer above the shared
     * registry is a per-file overlay that is often empty: walk the chain. */
    for (const CBMTypeRegistry *reg = base; reg && !project; reg = reg->fallback) {
        if (!cbm_registry_types_with_qn_prefix(reg, prefix, true, &scratch, &it))
            continue;
        for (int ti = cbm_qn_prefix_iter_next(&it); ti >= 0 && !project;
             ti = cbm_qn_prefix_iter_next(&it)) {
            project = java_is_project_type(&reg->types[ti]);
        }
    }
    cbm_arena_destroy(&scratch);
    int slot = ctx->ext_memo_next++ % JAVA_EXT_MEMO;
    ctx->ext_memo_pkg[slot] = prefix;
    ctx->ext_memo_val[slot] = !project;
    return !project;
}

/* A receiver type the registry does not know, spelled with a package the
 * project declares no type in (`org.jooq.DSLContext` from an import): a
 * library type. The package is the segments before the first capitalised
 * one, so a nested type (`com.acme.Order.OrderBuilder`, registered flattened
 * as `com.acme.OrderBuilder`) is judged by `com.acme`. Cross-file runs only —
 * the shared registry is the one that knows every project package, and its
 * type order makes the probe a binary search. A path-derived QN
 * (project-prefixed) is an unresolved project spelling, never a library. */
static bool java_receiver_is_external(JavaLSPContext *ctx, const char *recv_qn) {
    const CBMTypeRegistry *base = ctx->registry ? ctx->registry->fallback : NULL;
    if (!base || !recv_qn || !islower((unsigned char)recv_qn[0]))
        return false;
    size_t type = java_type_offset(recv_qn);
    if (type == 0)
        return false;
    size_t pkg_len = type - 1;
    const char *last = strrchr(recv_qn, '.');
    if (java_is_type_var_spelling(ctx, recv_qn, pkg_len, last + 1))
        return false;
    /* The project segment; a file at the repository root has a module QN
     * that is the project name alone. */
    const char *mod_dot = ctx->module_qn ? strchr(ctx->module_qn, '.') : NULL;
    size_t mod_len = mod_dot ? (size_t)(mod_dot - ctx->module_qn)
                             : (ctx->module_qn ? strlen(ctx->module_qn) : 0);
    if (mod_len && strncmp(recv_qn, ctx->module_qn, mod_len) == 0 && recv_qn[mod_len] == '.')
        return false;
    if (ctx->package_name && strlen(ctx->package_name) == pkg_len &&
        strncmp(ctx->package_name, recv_qn, pkg_len) == 0)
        return false;
    /* "org.jooq." */
    return java_package_is_external(ctx, base, cbm_arena_strndup(ctx->arena, recv_qn, pkg_len + 1));
}

/* A name for pass_external_refs.c (CBM_RESOLVED_NAME_ONLY), never an edge. */
static void java_emit_name(JavaLSPContext *ctx, const char *strategy, const char *callee_qn,
                           const char *reason) {
    if (!ctx->resolved_calls || !ctx->enclosing_method_qn || !callee_qn ||
        java_is_jdk_name(callee_qn)) {
        return;
    }
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_method_qn;
    rc.callee_qn = callee_qn;
    rc.strategy = strategy;
    rc.reason = reason;
    rc.kind = CBM_RESOLVED_NAME_ONLY;
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

/* What a name-only row says about a type, and of which member. */
typedef struct {
    const char *external;  /* strategy for a type outside the project */
    const char *inherited; /* for a project type that may inherit the member */
    char sep;              /* between type and member */
    const char *member;    /* NULL: the type itself */
} JavaNameForm;

static JavaNameForm java_call_form(const char *member) {
    return (JavaNameForm){CBM_JAVA_NAME_EXTERNAL, CBM_JAVA_NAME_INHERITED, '.', member};
}

static JavaNameForm java_use_form(const char *member) {
    return (JavaNameForm){CBM_JAVA_USE_EXTERNAL, CBM_JAVA_USE_INHERITED, '.', member};
}

static JavaNameForm java_chain_form(const char *steps) {
    return (JavaNameForm){CBM_JAVA_CHAIN_EXTERNAL, CBM_JAVA_CHAIN_INHERITED, CBM_JAVA_CHAIN_STEP,
                          steps};
}

static void java_emit_form(JavaLSPContext *ctx, const char *strategy, const char *type,
                           JavaNameForm form) {
    java_emit_name(
        ctx, strategy,
        form.member ? cbm_arena_sprintf(ctx->arena, "%s%c%s", type, form.sep, form.member) : type,
        NULL);
}

/* `name` in every package the file imports on demand, except those where the
 * project declares it. */
static void java_emit_on_demand_names(JavaLSPContext *ctx, const char *name, JavaNameForm form) {
    for (int i = 0; i < ctx->import_count; i++) {
        const char *target = ctx->import_target_qns[i];
        if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_ON_DEMAND || !target ||
            java_is_jdk_name(target)) {
            continue;
        }
        const char *type = cbm_arena_sprintf(ctx->arena, "%s.%s", target, name);
        if (!java_declared_type(ctx, type)) {
            java_emit_form(ctx, form.external, type, form);
        }
    }
}

/* `type` may be java_on_demand_library_type's first of several packages (or, for
 * `import x.Outer.*`, outer types): name the type in the others too. javac
 * refuses a file where two of them have it. */
static void java_emit_twins(JavaLSPContext *ctx, const char *type, JavaNameForm form) {
    size_t imported = 0; /* the longest on-demand import that type is in */
    for (int i = 0; i < ctx->import_count; i++) {
        const char *target = ctx->import_target_qns[i];
        size_t n = target ? strlen(target) : 0;
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_ON_DEMAND && n > imported &&
            strncmp(target, type, n) == 0 && type[n] == '.' &&
            isupper((unsigned char)type[n + 1])) {
            imported = n;
        }
    }
    const char *name = type + imported + 1;
    if (imported > 0 &&
        !java_import_spelled(ctx, cbm_arena_strndup(ctx->arena, name, strcspn(name, ".")))) {
        java_emit_on_demand_names(ctx, name, form);
    }
}

/* `type` (or its member) got no target in the project: keep the names it can
 * have outside. A project type has none, but may inherit the member. Cross-file
 * runs only: they know every type of the project. */
static void java_emit_outside_form(JavaLSPContext *ctx, const char *type, JavaNameForm form) {
    if (!type || !ctx->registry || !ctx->registry->fallback) {
        return;
    }
    const CBMRegisteredType *rt = java_declared_type(ctx, type);
    if (rt) {
        if (form.member && java_is_project_type(rt)) {
            java_emit_form(ctx, form.inherited, rt->qualified_name, form);
        }
        return;
    }
    if (java_is_type_spelling(type)) {
        /* No import names it: the file's own package, in another repository,
         * or a package that the project and a library share. */
        if (ctx->package_name && ctx->package_name[0]) {
            java_emit_form(ctx, form.external,
                           cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->package_name, type), form);
        }
        java_emit_on_demand_names(ctx, type, form);
    } else if (!java_is_path_qn(ctx, type) && islower((unsigned char)type[0]) &&
               java_type_offset(type) > 0) {
        java_emit_form(ctx, form.external, type, form);
        java_emit_twins(ctx, type, form);
    }
}

/* A call of type's member (NULL: its constructor). */
static void java_emit_outside(JavaLSPContext *ctx, const char *type, const char *member) {
    java_emit_outside_form(ctx, type, java_call_form(member));
}

/* A bare `mname()` or field name that no type around declares: a parent class in
 * another repository may, else an `import static x.*`. Which one is known once
 * the project's parent chain is (pass_external_refs.c). */
static void java_emit_inherited(JavaLSPContext *ctx, JavaNameForm form) {
    if (!ctx->registry || !ctx->registry->fallback || ctx->enclosing_class_depth == 0) {
        return;
    }
    for (int i = ctx->inner_base_count - 1; i >= 0; i--) {
        java_emit_outside_form(ctx, ctx->inner_bases[i], form);
    }
    for (int i = ctx->enclosing_class_depth - 1; i >= 0; i--) {
        java_emit_form(ctx, form.inherited, ctx->enclosing_class_stack[i], form);
    }
    const char *own = ctx->enclosing_class_stack[ctx->enclosing_class_depth - 1];
    for (int i = 0; i < ctx->import_count; i++) {
        const char *target = ctx->import_target_qns[i];
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_STATIC_OD && target &&
            !java_is_jdk_name(target) && !java_declared_type(ctx, target)) {
            java_emit_name(ctx, form.external,
                           cbm_arena_sprintf(ctx->arena, "%s%c%s", target, form.sep, form.member),
                           own);
        }
    }
}

static void java_emit_resolved_orig_kind(JavaLSPContext *ctx, const char *callee_qn,
                                         const char *orig, const char *strategy, float confidence,
                                         CBMResolvedKind kind) {
    if (!ctx->resolved_calls || !ctx->enclosing_method_qn || !callee_qn)
        return;
    if (kind == CBM_RESOLVED_INVOCATION && java_callee_is_external(ctx, callee_qn)) {
        strategy = "lsp_external";
    }
    if (ctx->names_only) {
        if (strcmp(strategy, "lsp_external") == 0) {
            java_emit_name(ctx, CBM_JAVA_NAME_EXTERNAL, callee_qn, NULL);
        }
        return;
    }
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_method_qn;
    rc.callee_qn = callee_qn;
    rc.strategy = strategy;
    rc.confidence = confidence;
    rc.kind = kind;
    // For data-flow resolutions, `reason` may carry the original textual
    // callee when it differs from the resolved target. NULL for normal calls.
    rc.reason = orig;
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

static void java_emit_resolved_orig(JavaLSPContext *ctx, const char *callee_qn, const char *orig,
                                    const char *strategy, float confidence) {
    java_emit_resolved_orig_kind(ctx, callee_qn, orig, strategy, confidence,
                                 CBM_RESOLVED_INVOCATION);
}

static void java_emit_resolved(JavaLSPContext *ctx, const char *callee_qn, const char *strategy,
                               float confidence) {
    java_emit_resolved_orig(ctx, callee_qn, NULL, strategy, confidence);
}

static void java_emit_resolved_reference(JavaLSPContext *ctx, const char *callee_qn,
                                         const char *strategy, float confidence) {
    java_emit_resolved_orig_kind(ctx, callee_qn, NULL, strategy, confidence,
                                 CBM_RESOLVED_CALL_REFERENCE);
}

static void java_stamp_resolved_site(JavaLSPContext *ctx, int first, TSNode site) {
    if (!ctx->resolved_calls || ts_node_is_null(site) || first < 0) {
        return;
    }
    for (int i = first; i < ctx->resolved_calls->count; i++) {
        ctx->resolved_calls->items[i].site_start_byte = ts_node_start_byte(site);
        ctx->resolved_calls->items[i].site_end_byte = ts_node_end_byte(site);
    }
}

static void java_emit_resolved_reference_at(JavaLSPContext *ctx, const char *callee_qn,
                                            const char *strategy, float confidence, TSNode site) {
    int first = ctx->resolved_calls ? ctx->resolved_calls->count : -1;
    java_emit_resolved_reference(ctx, callee_qn, strategy, confidence);
    java_stamp_resolved_site(ctx, first, site);
}

static void java_emit_unresolved_kind(JavaLSPContext *ctx, const char *expr_text,
                                      const char *reason, CBMResolvedKind kind) {
    if (!ctx->resolved_calls || !ctx->enclosing_method_qn || ctx->names_only)
        return;
    CBMResolvedCall rc = {0};
    rc.caller_qn = ctx->enclosing_method_qn;
    rc.callee_qn = expr_text ? expr_text : "?";
    rc.strategy = "lsp_unresolved";
    rc.confidence = 0.0f;
    rc.reason = reason;
    rc.kind = kind;
    cbm_resolvedcall_push(ctx->resolved_calls, ctx->arena, rc);
}

static void java_emit_unresolved(JavaLSPContext *ctx, const char *expr_text, const char *reason) {
    java_emit_unresolved_kind(ctx, expr_text, reason, CBM_RESOLVED_INVOCATION);
}

static void java_emit_unresolved_reference(JavaLSPContext *ctx, const char *expr_text,
                                           const char *reason) {
    java_emit_unresolved_kind(ctx, expr_text, reason, CBM_RESOLVED_CALL_REFERENCE);
}

static void java_emit_unresolved_reference_at(JavaLSPContext *ctx, const char *expr_text,
                                              const char *reason, TSNode site) {
    int first = ctx->resolved_calls ? ctx->resolved_calls->count : -1;
    java_emit_unresolved_reference(ctx, expr_text, reason);
    java_stamp_resolved_site(ctx, first, site);
}

/* Find a sole concrete in-project implementer of interface `iface_qn` that
 * declares method `mname`. Returns the implementer's QN when exactly ONE
 * exists (else NULL), and sets *out_count to the number found (capped at 2,
 * so 2 means "two or more"). Walks the registered-type parent chain to
 * confirm true subtyping. Mirrors the inline detection that used to live in
 * resolve_method_call so both the f-found and f-absent interface paths share
 * identical semantics. */
static const char *java_find_sole_impl(JavaLSPContext *ctx, const char *iface_qn, const char *mname,
                                       int *out_count) {
    const char *first = NULL; /* first distinct impl QN seen */
    int distinct = 0;         /* distinct impl classes (capped at 2) */
    const char *iface_dot = strrchr(iface_qn, '.');
    const char *iface_bare = iface_dot ? iface_dot + 1 : iface_qn;
    for (int ti = 0; ti < ctx->registry->type_count && distinct < 2; ti++) {
        const CBMRegisteredType *cand = &ctx->registry->types[ti];
        if (cand->is_interface || !cand->qualified_name || cand->alias_of)
            continue;
        /* Does cand declare `mname`? The method-name array is often empty for
         * fixture classes; the method REGISTRY is the authoritative source the
         * dispatch path already uses, so consult it first and fall back to the
         * name array. */
        bool has = cbm_registry_lookup_method(ctx->registry, cand->qualified_name, mname) != NULL;
        if (!has && cand->method_names) {
            for (int mi = 0; cand->method_names[mi]; mi++) {
                if (strcmp(cand->method_names[mi], mname) == 0) {
                    has = true;
                    break;
                }
            }
        }
        if (!has)
            continue;
        /* Subtype check: walk cand's supertype chain, matching iface by FULL
         * QN or BARE name. The registry holds duplicate type entries whose
         * `embedded_types` list a supertype sometimes by short name ("Shape")
         * and sometimes by full QN ("proj.Shape"); a full-QN-only comparison
         * silently misses the short-name form, so compare both. */
        const char *cur = cand->qualified_name;
        bool subtype = false;
        for (int hops = 0; hops < JAVA_LSP_MAX_INHERIT_HOPS && cur && !subtype; hops++) {
            const CBMRegisteredType *ct = cbm_registry_lookup_type(ctx->registry, cur);
            if (!ct || !ct->embedded_types)
                break;
            const char *next = NULL;
            for (int pi = 0; ct->embedded_types[pi]; pi++) {
                const char *e = ct->embedded_types[pi];
                const char *edot = strrchr(e, '.');
                const char *ebare = edot ? edot + 1 : e;
                if (strcmp(e, iface_qn) == 0 || strcmp(ebare, iface_bare) == 0) {
                    subtype = true;
                    break;
                }
                if (!next)
                    next = e; /* first supertype → continue the walk upward */
            }
            cur = next;
        }
        if (!subtype)
            continue;
        /* Count DISTINCT impl classes: the registry duplicates entries per
         * class, so dedup by QN — two entries of one class must not read as
         * two implementers. */
        if (!first) {
            first = cand->qualified_name;
            distinct = 1;
        } else if (strcmp(first, cand->qualified_name) != 0) {
            distinct = 2;
        }
    }
    if (out_count)
        *out_count = distinct;
    return distinct == 1 ? first : NULL;
}

/* Emit the resolution for an interface-typed receiver `iface_qn` calling
 * `mname`: a sole concrete in-project impl → lsp_interface_resolve (resolved
 * to that impl's method, with a synthesized QN when the method isn't in the
 * method registry); two-or-more impls → lsp_interface_dispatch on a synthesized
 * iface-qualified target. Returns true when it emitted (caller should return),
 * false when there is NO in-project implementer (impl_count == 0) so the caller
 * can fall back to dispatching on the interface's own method — this keeps JDK
 * interface calls (List/Stream/Predicate, no in-project impl) resolving via the
 * strict type_dispatch path instead of being downgraded to interface_dispatch. */
static bool java_emit_interface_resolution(JavaLSPContext *ctx, const char *iface_qn,
                                           const char *mname) {
    int impl_count = 0;
    const char *sole_impl = java_find_sole_impl(ctx, iface_qn, mname, &impl_count);
    if (impl_count == 1 && sole_impl) {
        const CBMRegisteredFunc *cf = cbm_registry_lookup_method(ctx->registry, sole_impl, mname);
        const char *target =
            cf ? cf->qualified_name : cbm_arena_sprintf(ctx->arena, "%s.%s", sole_impl, mname);
        java_emit_resolved(ctx, target, "lsp_interface_resolve", 0.85f);
        return true;
    }
    if (impl_count >= 2) {
        java_emit_resolved(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", iface_qn, mname),
                           "lsp_interface_dispatch", 0.80f);
        return true;
    }
    return false; /* impl_count == 0: caller falls back to type_dispatch. */
}

/* The name of an expression that can only be a type nothing resolved: `Wide` in
 * `Wide.of()` when it is no variable. NULL for any other expression. */
static const char *java_type_spelled_by(JavaLSPContext *ctx, TSNode expr) {
    if (strcmp(ts_node_type(expr), "identifier") != 0) {
        return NULL;
    }
    char *name = java_node_text(ctx, expr);
    return name && java_is_type_spelling(name) && !cbm_scope_contains(ctx->current_scope, name)
               ? name
               : NULL;
}

/* ── Uses that are no call ──────────────────────────────────────────
 *
 * A constant read, a type that is only named (a parameter, a cast, a catch), and
 * a member reached through a value whose type another repository declares. None
 * of them has an edge; pass_external_refs.c keeps their names. Cross-file runs
 * only: they know every type of the project. */

static bool java_notes_uses(const JavaLSPContext *ctx) {
    return ctx->registry && ctx->registry->fallback && ctx->resolved_calls &&
           ctx->enclosing_method_qn;
}

/* False when this method or class has noted the same spelling already. */
static bool java_use_is_new(JavaLSPContext *ctx, const char *spelled) {
    if (ctx->use_memo_owner != ctx->enclosing_method_qn) {
        ctx->use_memo_owner = ctx->enclosing_method_qn;
        ctx->use_memo_count = 0;
    }
    int filled = ctx->use_memo_count < JAVA_USE_MEMO ? ctx->use_memo_count : JAVA_USE_MEMO;
    for (int i = 0; i < filled; i++) {
        if (strcmp(ctx->use_memo[i], spelled) == 0) {
            return false;
        }
    }
    ctx->use_memo[ctx->use_memo_count++ % JAVA_USE_MEMO] = spelled;
    return true;
}

static bool java_is_one_of(const char *name, const char *const *list) {
    for (int i = 0; list[i]; i++) {
        if (strcmp(list[i], name) == 0) {
            return true;
        }
    }
    return false;
}

/* The type a name spells: `Task`, `Outer.Inner`, `com.lib.Task`. */
static void java_note_type(JavaLSPContext *ctx, TSNode node) {
    /* java.lang types java_resolve_type_name does not list. */
    static const char *const lang[] = {
        "var",         "Override", "Deprecated", "SuppressWarnings", "FunctionalInterface",
        "SafeVarargs", NULL};
    char *text = java_node_text(ctx, node);
    if (!text || java_is_one_of(text, lang) || !java_use_is_new(ctx, text)) {
        return;
    }
    size_t head_len = strcspn(text, ".");
    const char *type = text;
    if (!text[head_len] || isupper((unsigned char)text[0])) {
        const char *head = java_resolve_type_name(
            ctx, text[head_len] ? cbm_arena_strndup(ctx->arena, text, head_len) : text);
        if (head) {
            type = cbm_arena_sprintf(ctx->arena, "%s%s", head, text + head_len);
        }
    }
    if (!java_bound_of(ctx, type)) { /* a type variable: its bound is noted where it is declared */
        java_emit_outside_form(ctx, type, java_use_form(NULL));
    }
}

/* True for the type of a call or field that no project type answers to: a simple
 * name, or one the registry could only put in the package of the file that
 * declares the member (parse_param_text_full). Its imports are not known here. */
static bool java_is_foreign_spelling(const JavaLSPContext *ctx, TSNode expr, const char *type) {
    const char *kind = ts_node_type(expr);
    return type && (strcmp(kind, "method_invocation") == 0 || strcmp(kind, "field_access") == 0) &&
           (!strchr(type, '.') ||
            (java_is_path_qn(ctx, type) && !cbm_registry_lookup_type(ctx->registry, type)));
}

/* The type of the value (or the type itself) before the dot of `expr.member`.
 * NULL when the file does not tell. */
static const char *java_owner_type(JavaLSPContext *ctx, TSNode expr) {
    if (strcmp(ts_node_type(expr), "super") == 0) {
        return ctx->enclosing_super_qn;
    }
    const CBMType *t = java_eval_expr_type(ctx, expr);
    const char *type = NULL;
    if (t && t->kind == CBM_TYPE_NAMED) {
        type = t->data.named.qualified_name;
        const char *bound =
            strcmp(ts_node_type(expr), "identifier") == 0 ? java_bound_of(ctx, type) : NULL;
        type = bound ? bound : type;
    } else if (t && t->kind == CBM_TYPE_TEMPLATE) {
        type = t->data.template_type.template_name;
    } else {
        return java_type_spelled_by(ctx, expr);
    }
    return java_is_foreign_spelling(ctx, expr, type) ? NULL : type;
}

/* The class outside the project that `import static x.Type.name` names. */
static const char *java_static_import_owner(JavaLSPContext *ctx, const char *name) {
    for (int i = java_import_first(ctx, name); i >= 0; i = java_import_next(ctx, name, i)) {
        const char *target = ctx->import_target_qns[i];
        const char *dot = target ? strrchr(target, '.') : NULL;
        if (ctx->import_kinds[i] == CBM_JAVA_IMPORT_STATIC && dot) {
            return cbm_arena_strndup(ctx->arena, target, (size_t)(dot - target));
        }
    }
    return NULL;
}

/* What these return is the JDK's: a chain through or to one of them leads to no
 * type of another repository. By name, as the type is not known: a `toString` of
 * its own is given up for the many of java.lang. */
static bool java_leads_to_jdk(const char *member) {
    static const char *const names[] = {
        "equals",   "equalsIgnoreCase", "hashCode",    "toString",    "getClass",    "trim",
        "length",   "substring",        "startsWith",  "endsWith",    "charAt",      "compareTo",
        "intValue", "longValue",        "doubleValue", "toUpperCase", "toLowerCase", NULL};
    return java_is_one_of(member, names);
}

/* An expression of a type only another repository knows, as the type it starts
 * from and the steps from there: `a.getB().c` is A and "getB()#c". NULL when it
 * is no such expression. *bare: it starts from a bare name, so from any class
 * around may have it, not only the one returned. */
static const char *java_chain_of(JavaLSPContext *ctx, TSNode expr, const char **steps, bool *bare,
                                 int depth) {
    enum { MAX_STEPS = 16 };
    const char *kind = ts_node_is_null(expr) ? "" : ts_node_type(expr);
    if (depth >= MAX_STEPS) {
        return NULL;
    }
    if (strcmp(kind, "parenthesized_expression") == 0) {
        return java_chain_of(ctx, ts_node_named_child(expr, 0), steps, bare, depth + 1);
    }
    if (strcmp(kind, "array_access") == 0) {
        return java_chain_of(ctx, ts_node_child_by_field_name(expr, "array", 5), steps, bare,
                             depth + 1);
    }
    if (strcmp(kind, "ternary_expression") == 0) { /* both sides have the type */
        return java_chain_of(ctx, ts_node_child_by_field_name(expr, "consequence", 11), steps, bare,
                             depth + 1);
    }
    bool call = strcmp(kind, "method_invocation") == 0;
    bool access = strcmp(kind, "field_access") == 0;
    if (!call && !access && strcmp(kind, "identifier") != 0) {
        return NULL;
    }
    TSNode name_node = call     ? ts_node_child_by_field_name(expr, "name", 4)
                       : access ? ts_node_child_by_field_name(expr, "field", 5)
                                : expr;
    char *name = ts_node_is_null(name_node) ? NULL : java_node_text(ctx, name_node);
    if (!name || java_leads_to_jdk(name)) {
        return NULL;
    }
    const char *step = call ? cbm_arena_sprintf(ctx->arena, "%s()", name) : name;
    TSNode obj = call || access ? ts_node_child_by_field_name(expr, "object", 6) : (TSNode){0};
    const char *owner = NULL;
    if (!ts_node_is_null(obj)) {
        owner = java_owner_type(ctx, obj);
        const char *before = NULL;
        if (!owner) {
            owner = java_chain_of(ctx, obj, &before, bare, depth + 1);
            step = owner
                       ? cbm_arena_sprintf(ctx->arena, "%s%c%s", before, CBM_JAVA_CHAIN_STEP, step)
                       : step;
        }
        if (before) {
            *steps = step;
            return owner;
        }
    } else if (!call && cbm_scope_contains(ctx->current_scope, name)) {
        return NULL; /* a variable whose type is not known */
    } else {
        owner = java_static_import_owner(ctx, name);
        *bare = !owner;
        owner = owner ? owner : ctx->enclosing_class_qn; /* its own, or inherited */
    }
    if (!owner || java_is_jdk_name(owner)) {
        return NULL;
    }
    *steps = step;
    return owner;
}

/* `member`, a method when called, of a value that java_chain_of can name. */
static void java_emit_chain(JavaLSPContext *ctx, TSNode expr, const char *member, bool call) {
    const char *steps = NULL;
    bool bare = false;
    const char *owner = java_notes_uses(ctx) && !java_leads_to_jdk(member)
                            ? java_chain_of(ctx, expr, &steps, &bare, 0)
                            : NULL;
    if (!owner) {
        return;
    }
    JavaNameForm form = java_chain_form(cbm_arena_sprintf(
        ctx->arena, "%s%c%s%s", steps, CBM_JAVA_CHAIN_STEP, member, call ? "()" : ""));
    if (bare) {
        java_emit_inherited(ctx, form);
    } else {
        java_emit_outside_form(ctx, owner, form);
    }
}

/* A bare name in an expression that no scope or class of the project has: a
 * constant imported by name, or a field of a parent in another repository. */
static void java_note_identifier(JavaLSPContext *ctx, TSNode node) {
    char *name = java_node_text(ctx, node);
    if (!name || java_is_type_spelling(name) || cbm_scope_contains(ctx->current_scope, name) ||
        !java_use_is_new(ctx, name)) {
        return;
    }
    const char *owner = java_static_import_owner(ctx, name);
    if (owner) {
        java_emit_outside_form(ctx, owner, java_use_form(name));
        return;
    }
    for (int i = ctx->enclosing_class_depth - 1; i >= 0; i--) {
        if (!cbm_type_is_unknown(
                java_lookup_field_type(ctx, ctx->enclosing_class_stack[i], name))) {
            return;
        }
    }
    if (!isupper((unsigned char)name[0]) || !java_resolve_type_name(ctx, name)) {
        java_emit_inherited(ctx, java_use_form(name));
    }
}

/* `expr.field` read, or the qualified name of a type. True for the latter: its
 * parts are no expressions. */
static bool java_note_field_access(JavaLSPContext *ctx, TSNode node) {
    const char *type = java_type_of_access(ctx, node);
    if (type) {
        java_emit_outside_form(ctx, type, java_use_form(NULL));
        return true;
    }
    TSNode obj = ts_node_child_by_field_name(node, "object", 6);
    TSNode field = ts_node_child_by_field_name(node, "field", 5);
    char *name = ts_node_is_null(field) ? NULL : java_node_text(ctx, field);
    if (!name || ts_node_is_null(obj) || strcmp(name, "length") == 0) {
        return false;
    }
    const char *owner = java_owner_type(ctx, obj);
    if (!owner) {
        java_emit_chain(ctx, obj, name, false);
    } else if (cbm_type_is_unknown(java_lookup_field_type(ctx, owner, name))) {
        java_emit_outside_form(ctx, owner, java_use_form(name));
    }
    return false;
}

/* `case FOO:`: a constant of the enum the switch looks at, or any constant. */
static void java_note_case(JavaLSPContext *ctx, TSNode node) {
    char *name = java_node_text(ctx, node);
    TSNode subject = ctx->switch_subject;
    while (!ts_node_is_null(subject) &&
           strcmp(ts_node_type(subject), "parenthesized_expression") == 0) {
        subject = ts_node_named_child(subject, 0);
    }
    if (!name || ts_node_is_null(subject)) {
        return;
    }
    const CBMType *t = java_eval_expr_type(ctx, subject);
    bool named = t && t->kind == CBM_TYPE_NAMED;
    const char *owner = named ? java_owner_type(ctx, subject) : NULL;
    if (owner && !java_is_jdk_name(owner)) {
        java_emit_outside_form(ctx, owner, java_use_form(name));
        return;
    }
    if (named ? !owner : cbm_type_is_unknown(t)) {
        java_emit_chain(ctx, subject, name, false);
    }
    java_note_identifier(ctx, node);
}

/* Whether child, an identifier under parent, is a value and not a name being
 * declared, a label, or the member half of a selector. */
static bool java_identifier_is_value(TSNode parent, TSNode child) {
    static const char *const names_only[] = {"labeled_statement",        "break_statement",
                                             "continue_statement",       "inferred_parameters",
                                             "scoped_identifier",        "scoped_type_identifier",
                                             "method_reference",         "type_pattern",
                                             "record_pattern_component", "record_pattern",
                                             "marker_annotation",        "annotation",
                                             "package_declaration",      NULL};
    static const char *const fields[] = {"name", "field", "key", "parameters"};
    if (java_is_one_of(ts_node_type(parent), names_only)) {
        return false;
    }
    for (size_t i = 0; i < sizeof(fields) / sizeof(fields[0]); i++) {
        TSNode named = ts_node_child_by_field_name(parent, fields[i], (uint32_t)strlen(fields[i]));
        if (!ts_node_is_null(named) && ts_node_eq(named, child)) {
            return false;
        }
    }
    return true;
}

/* The uses in node itself; its children are walked after it. True when they
 * need no walk. */
static bool java_note_uses(JavaLSPContext *ctx, TSNode node, const char *kind) {
    if (strcmp(kind, "type_identifier") == 0 || strcmp(kind, "scoped_type_identifier") == 0) {
        java_note_type(ctx, node);
        return true;
    }
    if (strcmp(kind, "field_access") == 0) {
        return java_note_field_access(ctx, node);
    }
    if (strcmp(kind, "marker_annotation") == 0 || strcmp(kind, "annotation") == 0) {
        TSNode name = ts_node_child_by_field_name(node, "name", 4);
        if (!ts_node_is_null(name)) {
            java_note_type(ctx, name);
        }
        return false;
    }
    bool label = strcmp(kind, "switch_label") == 0;
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(node, i);
        if (strcmp(ts_node_type(c), "identifier") != 0) {
            continue;
        }
        if (label) {
            java_note_case(ctx, c);
        } else if (java_identifier_is_value(node, c)) {
            java_note_identifier(ctx, c);
        }
    }
    return false;
}

/* The bound of a type variable is kept in the scope that declares it, under a
 * name no variable has. */
static char *java_bound_key(JavaLSPContext *ctx, const char *variable) {
    return cbm_arena_sprintf(ctx->arena, "<%s>", variable);
}

/* BaseUser for the type U of a variable, inside `<U extends BaseUser>`. */
static const char *java_bound_of(JavaLSPContext *ctx, const char *type) {
    const char *dot = type ? strrchr(type, '.') : NULL;
    if (!type || !ctx->registry || (dot && !java_is_path_qn(ctx, type)) ||
        cbm_registry_lookup_type(ctx->registry, type)) {
        return NULL;
    }
    const char *key = java_bound_key(ctx, dot ? dot + 1 : type);
    if (!key || !cbm_scope_contains(ctx->current_scope, key)) {
        return NULL;
    }
    const CBMType *t = cbm_scope_lookup(ctx->current_scope, key);
    return t && t->kind == CBM_TYPE_NAMED      ? t->data.named.qualified_name
           : t && t->kind == CBM_TYPE_TEMPLATE ? t->data.template_type.template_name
                                               : NULL;
}

/* `<U extends BaseUser>` of a class or method: its members may return a U, and
 * its variables have what a BaseUser has. */
static void java_note_type_variables(JavaLSPContext *ctx, TSNode decl) {
    TSNode params = child_by_kind(decl, "type_parameters");
    uint32_t n =
        ts_node_is_null(params) || !java_notes_uses(ctx) ? 0 : ts_node_named_child_count(params);
    for (uint32_t i = 0; i < n; i++) {
        TSNode param = ts_node_named_child(params, i);
        TSNode bound = child_by_kind(param, "type_bound");
        TSNode name = child_by_kind(param, "type_identifier");
        if (ts_node_is_null(name)) {
            name = child_by_kind(param, "identifier");
        }
        if (!ts_node_is_null(bound) && ts_node_named_child_count(bound) > 0 &&
            !ts_node_is_null(name)) {
            char *variable = java_node_text(ctx, name);
            if (!variable) {
                continue;
            }
            java_emit_name(ctx, CBM_JAVA_TYPE_VARIABLE, variable,
                           java_node_text(ctx, ts_node_named_child(bound, 0)));
            cbm_scope_bind(ctx->current_scope, java_bound_key(ctx, variable),
                           java_parse_type_node(ctx, ts_node_named_child(bound, 0)));
        }
    }
}

/* Walk an expression whose parent is not walked: a bare name in it has nobody
 * else to note it. */
static void java_walk_value(JavaLSPContext *ctx, TSNode node) {
    if (!ts_node_is_null(node) && strcmp(ts_node_type(node), "identifier") == 0 &&
        java_notes_uses(ctx)) {
        java_note_identifier(ctx, node);
    }
    java_resolve_calls_in_node(ctx, node);
}

/* The left side of `expr::name`: a value, or the type the reference is of. */
static void java_note_reference(JavaLSPContext *ctx, TSNode mref) {
    uint32_t n = ts_node_named_child_count(mref);
    if (!java_notes_uses(ctx) || n < 2) {
        return;
    }
    TSNode lhs = ts_node_named_child(mref, 0);
    char *name = java_node_text(ctx, ts_node_named_child(mref, n - 1));
    if (strcmp(ts_node_type(lhs), "identifier") == 0) {
        java_note_identifier(ctx, lhs);
    } else if (strcmp(ts_node_type(lhs), "super") != 0 && strcmp(ts_node_type(lhs), "this") != 0) {
        java_resolve_calls_in_node(ctx, lhs);
    }
    if (name && !java_owner_type(ctx, lhs)) {
        java_emit_chain(ctx, lhs, name, true);
    }
}

/* The types and constants in what stands around a body: annotations, type
 * parameters, parents, the return type, parameters, `throws`. */
static void java_note_header(JavaLSPContext *ctx, TSNode decl) {
    static const char *const kinds[] = {
        "modifiers",          "type_parameters",   "superclass", "super_interfaces",
        "extends_interfaces", "formal_parameters", "throws",     NULL};
    if (!java_notes_uses(ctx)) {
        return;
    }
    TSNode type = ts_node_child_by_field_name(decl, "type", 4);
    if (!ts_node_is_null(type)) {
        java_resolve_calls_in_node(ctx, type);
    }
    uint32_t n = ts_node_named_child_count(decl);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(decl, i);
        if (java_is_one_of(ts_node_type(c), kinds)) {
            java_resolve_calls_in_node(ctx, c);
        }
    }
}

static void resolve_method_call(JavaLSPContext *ctx, TSNode call) {
    TSNode obj = ts_node_child_by_field_name(call, "object", 6);
    TSNode name_node = ts_node_child_by_field_name(call, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *mname = java_node_text(ctx, name_node);
    if (!mname)
        return;
    int arity = count_call_args(call);

    /* Bare call: `foo()`. */
    if (ts_node_is_null(obj)) {
        if (ctx->enclosing_class_qn) {
            const CBMRegisteredFunc *f =
                java_lookup_method(ctx, ctx->enclosing_class_qn, mname, arity);
            if (f) {
                const char *strategy = "lsp_type_dispatch";
                if (f->receiver_type && strcmp(f->receiver_type, ctx->enclosing_class_qn) != 0) {
                    strategy = "lsp_inherited_dispatch";
                }
                java_emit_resolved(ctx, f->qualified_name, strategy, 0.95f);
                return;
            }
        }
        /* JLS §15.12.1: a bare call inside an inner class also looks up the
         * call against each enclosing-class scope. Walk outer classes. */
        for (int i = ctx->enclosing_class_depth - 2; i >= 0; i--) {
            const char *outer = ctx->enclosing_class_stack[i];
            if (!outer)
                continue;
            const CBMRegisteredFunc *f = java_lookup_method(ctx, outer, mname, arity);
            if (f) {
                java_emit_resolved(ctx, f->qualified_name, "lsp_outer_dispatch", 0.92f);
                return;
            }
        }
        /* Static import. */
        for (int i = java_import_first(ctx, mname); i >= 0; i = java_import_next(ctx, mname, i)) {
            if (ctx->import_kinds[i] != CBM_JAVA_IMPORT_STATIC)
                continue;
            if (strcmp(ctx->import_local_names[i], mname) != 0)
                continue;
            const char *target = ctx->import_target_qns[i];
            const char *last_dot = strrchr(target, '.');
            if (!last_dot)
                continue;
            char *cls = cbm_arena_strndup(ctx->arena, target, (size_t)(last_dot - target));
            const CBMRegisteredFunc *f = java_lookup_method(ctx, cls, mname, arity);
            if (!f && ctx->registry) {
                /* The import is written package-qualified ("demo.Util"), but the
                 * class is registered under the project/directory QN
                 * ("<proj>.Util") when the `package` declaration and the file's
                 * directory differ. Resolve the import's class by its short name
                 * against the registry and retry — preferring an in-module match.
                 * Mirrors the C++ short-name type fallback. */
                const char *cls_dot = strrchr(cls, '.');
                const char *cls_short = cls_dot ? cls_dot + 1 : cls;
                size_t sl = strlen(cls_short);
                for (int ti = 0; ti < ctx->registry->type_count && !f; ti++) {
                    const char *q = ctx->registry->types[ti].qualified_name;
                    if (!q) {
                        continue;
                    }
                    size_t ql = strlen(q);
                    if (ql > sl + 1 && q[ql - sl - 1] == '.' &&
                        strcmp(q + ql - sl, cls_short) == 0) {
                        f = java_lookup_method(ctx, q, mname, arity);
                    }
                }
            }
            if (f) {
                java_emit_resolved(ctx, f->qualified_name, "lsp_static_import", 0.92f);
                return;
            }
            /* A static import of a library class: no project method is the
             * target (`any()` from Mockito is not the project's `any`). */
            if (java_receiver_is_external(ctx, cls)) {
                java_emit_resolved(ctx, target, "lsp_external", 0.90f);
                return;
            }
            /* Couldn't find the method — emit the qualified path anyway so
             * the registry-name resolver can pick it up. */
            java_emit_resolved(ctx, target, "lsp_static_import_text", 0.80f);
            java_emit_outside(ctx, cls, mname);
            return;
        }
        /* Fall back to default: emit unresolved. */
        java_emit_unresolved(ctx, mname, "no_enclosing_class");
        java_emit_inherited(ctx, java_call_form(mname));
        return;
    }

    /* `super.method()` */
    if (strcmp(ts_node_type(obj), "super") == 0) {
        const char *super_qn =
            ctx->enclosing_super_qn ? ctx->enclosing_super_qn : "java.lang.Object";
        const CBMRegisteredFunc *f = java_lookup_method(ctx, super_qn, mname, arity);
        if (f) {
            java_emit_resolved(ctx, f->qualified_name, "lsp_super_dispatch", 0.95f);
            return;
        }
        java_emit_unresolved(ctx, mname, "super_no_match");
        java_emit_outside(ctx, super_qn, mname);
        return;
    }

    /* `this.method()` */
    if (strcmp(ts_node_type(obj), "this") == 0) {
        if (ctx->enclosing_class_qn) {
            const CBMRegisteredFunc *f =
                java_lookup_method(ctx, ctx->enclosing_class_qn, mname, arity);
            if (f) {
                java_emit_resolved(ctx, f->qualified_name, "lsp_this_dispatch", 0.95f);
                return;
            }
        }
        java_emit_unresolved(ctx, mname, "this_no_match");
        java_emit_outside(ctx, ctx->enclosing_class_qn, mname);
        return;
    }

    /* Static call via classname. */
    if (strcmp(ts_node_type(obj), "identifier") == 0) {
        char *oname = java_node_text(ctx, obj);
        if (oname && cbm_type_is_unknown(cbm_scope_lookup(ctx->current_scope, oname))) {
            const char *cls_qn = java_resolve_type_name(ctx, oname);
            if (cls_qn) {
                const CBMRegisteredFunc *f = java_lookup_method(ctx, cls_qn, mname, arity);
                if (f) {
                    java_emit_resolved(ctx, f->qualified_name, "lsp_static_call", 0.95f);
                    return;
                }
            }
        }
    }

    /* Instance dispatch. */
    const CBMType *recv = java_eval_expr_type(ctx, obj);
    const CBMType *base = recv;
    const char *recv_qn = NULL;
    if (base && base->kind == CBM_TYPE_NAMED)
        recv_qn = base->data.named.qualified_name;
    else if (base && base->kind == CBM_TYPE_TEMPLATE)
        recv_qn = base->data.template_type.template_name;

    if (recv_qn) {
        const CBMRegisteredFunc *f = java_lookup_method(ctx, recv_qn, mname, arity);
        if (f) {
            /* When the receiver is an interface, java_lookup_method finds the
             * interface's OWN (abstract/default) method. Prefer resolving to a
             * sole concrete in-project implementer first; only fall through to
             * type_dispatch on the interface method when there is NO in-project
             * impl (e.g. JDK List/Stream/Predicate), keeping those strict. */
            const CBMRegisteredType *rt0 = cbm_registry_lookup_type(ctx->registry, recv_qn);
            if (rt0 && rt0->is_interface && java_emit_interface_resolution(ctx, recv_qn, mname)) {
                return;
            }
            const char *strategy = "lsp_type_dispatch";
            if (f->receiver_type && strcmp(f->receiver_type, recv_qn) != 0) {
                strategy = "lsp_inherited_dispatch";
            }
            java_emit_resolved(ctx, f->qualified_name, strategy, 0.95f);
            return;
        }
        /* Interface dispatch with no directly-registered method: resolve to a
         * sole concrete impl, else a synthesized iface-qualified dispatch. */
        const CBMRegisteredType *rt = cbm_registry_lookup_type(ctx->registry, recv_qn);
        if (rt && rt->is_interface) {
            if (java_emit_interface_resolution(ctx, recv_qn, mname)) {
                return;
            }
            java_emit_resolved(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", recv_qn, mname),
                               "lsp_interface_dispatch", 0.80f);
            java_emit_outside(ctx, recv_qn, mname);
            return;
        }
        /* A library type the registry does not hold: no method of it can be
         * looked up, but no project method is its target either. A seeded
         * JDK type with no such method stays a diagnostic below, as Rust's
         * gate (#2053) needs a positively resolved std method. */
        if (!rt && java_receiver_is_external(ctx, recv_qn)) {
            java_emit_resolved(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", recv_qn, mname),
                               "lsp_external", 0.90f);
            java_emit_twins(ctx, recv_qn, java_call_form(mname));
            return;
        }
        java_emit_unresolved(ctx, cbm_arena_sprintf(ctx->arena, "%s.%s", recv_qn, mname),
                             "no_method_match");
        if (java_is_foreign_spelling(ctx, obj, recv_qn)) {
            java_emit_chain(ctx, obj, mname, true);
        } else {
            const char *bound =
                strcmp(ts_node_type(obj), "identifier") == 0 ? java_bound_of(ctx, recv_qn) : NULL;
            java_emit_outside(ctx, bound ? bound : recv_qn, mname);
        }
        return;
    }

    java_emit_unresolved(ctx, mname, "no_receiver_type");
    java_emit_outside(ctx, java_type_spelled_by(ctx, obj), mname);
    java_emit_chain(ctx, obj, mname, true);
}

/* ── Functional-interface SAM table + lambda inference ──────────────
 *
 * Java functional interfaces define a Single Abstract Method (SAM); when a
 * lambda or method reference is passed as that arg, the lambda's parameter
 * types come from the SAM's parameter types after generic substitution
 * from the receiver context (JLS §15.27.3). Without this, lambda-body type
 * resolution degrades to UNKNOWN — the single biggest gap vs JDT-LS.
 *
 * Strategy:
 *   - Hand-coded table of common functional interfaces → (sam_name, arity).
 *   - When walking a method_invocation, check each arg position; if the
 *     resolved method's param-type at that position is a known FI, bind
 *     the lambda's formal_parameters to the SAM's parameter types
 *     (substituted from the receiver's template args), then recursively
 *     walk the lambda body in that scope.
 *
 * Coverage: java.util.function.* (21 entries), Runnable, Comparable,
 * Comparator, Iterable.iterator (rarely used as a SAM target but cheap
 * to include), Callable (java.util.concurrent). Adding more is one-line. */

typedef struct {
    const char *qn;  /* fully-qualified functional interface */
    const char *sam; /* the SAM method's short name */
    int arity;       /* number of params on the SAM */
} JavaSAMSpec;

static const JavaSAMSpec JAVA_SAM_TABLE[] = {
    {"java.util.function.Function", "apply", 1},
    {"java.util.function.BiFunction", "apply", 2},
    {"java.util.function.UnaryOperator", "apply", 1},
    {"java.util.function.BinaryOperator", "apply", 2},
    {"java.util.function.Predicate", "test", 1},
    {"java.util.function.BiPredicate", "test", 2},
    {"java.util.function.Consumer", "accept", 1},
    {"java.util.function.BiConsumer", "accept", 2},
    {"java.util.function.Supplier", "get", 0},
    {"java.util.function.IntFunction", "apply", 1},
    {"java.util.function.LongFunction", "apply", 1},
    {"java.util.function.DoubleFunction", "apply", 1},
    {"java.util.function.IntPredicate", "test", 1},
    {"java.util.function.LongPredicate", "test", 1},
    {"java.util.function.DoublePredicate", "test", 1},
    {"java.util.function.IntConsumer", "accept", 1},
    {"java.util.function.LongConsumer", "accept", 1},
    {"java.util.function.DoubleConsumer", "accept", 1},
    {"java.util.function.IntSupplier", "getAsInt", 0},
    {"java.util.function.LongSupplier", "getAsLong", 0},
    {"java.util.function.DoubleSupplier", "getAsDouble", 0},
    {"java.util.function.BooleanSupplier", "getAsBoolean", 0},
    {"java.util.function.ToIntFunction", "applyAsInt", 1},
    {"java.util.function.ToLongFunction", "applyAsLong", 1},
    {"java.util.function.ToDoubleFunction", "applyAsDouble", 1},
    {"java.lang.Runnable", "run", 0},
    {"java.util.Comparator", "compare", 2},
    {"java.lang.Comparable", "compareTo", 1},
    {"java.util.concurrent.Callable", "call", 0},
    {NULL, NULL, 0},
};

static const JavaSAMSpec *find_sam(const char *qn) {
    if (!qn)
        return NULL;
    for (int i = 0; JAVA_SAM_TABLE[i].qn; i++) {
        if (strcmp(JAVA_SAM_TABLE[i].qn, qn) == 0)
            return &JAVA_SAM_TABLE[i];
    }
    return NULL;
}

/* Compute the SAM's `param_idx`-th parameter type for a functional interface
 * `fi_qn` parameterized with `targs`. Returns cbm_type_unknown() when the
 * parametric mapping isn't modeled (e.g. specialized primitive variants). */
static const CBMType *sam_param_type(CBMArena *a, const char *fi_qn, int param_idx,
                                     const CBMType *const *targs, int targ_count) {
    if (!fi_qn)
        return cbm_type_unknown();

    /* Single-template-arg interfaces where SAM uses targ[0]. */
    static const char *single_t[] = {
        "java.util.function.Function",
        "java.util.function.UnaryOperator",
        "java.util.function.Predicate",
        "java.util.function.Consumer",
        "java.util.function.IntFunction",
        "java.util.function.LongFunction",
        "java.util.function.DoubleFunction",
        "java.util.function.ToIntFunction",
        "java.util.function.ToLongFunction",
        "java.util.function.ToDoubleFunction",
        NULL,
    };
    for (int i = 0; single_t[i]; i++) {
        if (strcmp(single_t[i], fi_qn) == 0 && param_idx == 0 && targ_count >= 1) {
            return targs[0] ? targs[0] : cbm_type_unknown();
        }
    }
    /* Two-template-arg, two-param interfaces — params map to targs[0], targs[1]. */
    if (strcmp(fi_qn, "java.util.function.BiFunction") == 0 ||
        strcmp(fi_qn, "java.util.function.BiPredicate") == 0 ||
        strcmp(fi_qn, "java.util.function.BiConsumer") == 0 ||
        strcmp(fi_qn, "java.util.function.BinaryOperator") == 0) {
        if (param_idx <= 1 && targ_count > param_idx) {
            return targs[param_idx] ? targs[param_idx] : cbm_type_unknown();
        }
    }
    /* Comparator<T>.compare(T, T) — both params share targ[0]. */
    if (strcmp(fi_qn, "java.util.Comparator") == 0) {
        if (param_idx <= 1 && targ_count >= 1) {
            return targs[0] ? targs[0] : cbm_type_unknown();
        }
    }
    /* Comparable<T>.compareTo(T) — single param of type targ[0]. */
    if (strcmp(fi_qn, "java.lang.Comparable") == 0) {
        if (param_idx == 0 && targ_count >= 1) {
            return targs[0] ? targs[0] : cbm_type_unknown();
        }
    }
    /* Primitive-specialized interfaces — SAM param is a Java primitive. */
    if (strcmp(fi_qn, "java.util.function.IntPredicate") == 0 ||
        strcmp(fi_qn, "java.util.function.IntConsumer") == 0) {
        return cbm_type_builtin(a, "int");
    }
    if (strcmp(fi_qn, "java.util.function.LongPredicate") == 0 ||
        strcmp(fi_qn, "java.util.function.LongConsumer") == 0) {
        return cbm_type_builtin(a, "long");
    }
    if (strcmp(fi_qn, "java.util.function.DoublePredicate") == 0 ||
        strcmp(fi_qn, "java.util.function.DoubleConsumer") == 0) {
        return cbm_type_builtin(a, "double");
    }
    return cbm_type_unknown();
}

/* Heuristic table mapping (receiver kind, method name) → lambda arg shape.
 *
 * Used when the registry's CBMRegisteredFunc lacks param-type metadata
 * (most stdlib registrations are return-only) but the receiver's template
 * args make the SAM-arg type unambiguous.
 *
 * Returns true and fills out_arity + out_param[0..1] when a heuristic
 * matches. The lambda binder then uses these directly without going
 * through the SAM-spec table. */
static bool method_implies_lambda_args(const char *recv_qn, const char *method_name,
                                       const CBMType *const *targs, int targ_count, int *out_arity,
                                       const CBMType **out_param0, const CBMType **out_param1) {
    *out_arity = 0;
    *out_param0 = NULL;
    *out_param1 = NULL;
    if (!recv_qn || !method_name || !targs || targ_count <= 0)
        return false;

    /* 1-param lambdas over T0 — Predicate / Consumer / Function shapes. */
    static const char *one_arg_methods[] = {
        "forEach",         "filter",   "map",       "flatMap",     "peek",      "removeIf",
        "anyMatch",        "allMatch", "noneMatch", "takeWhile",   "dropWhile", "ifPresent",
        "ifPresentOrElse", "mapToInt", "mapToLong", "mapToDouble", "filter",    NULL,
    };
    for (int i = 0; one_arg_methods[i]; i++) {
        if (strcmp(method_name, one_arg_methods[i]) == 0) {
            *out_arity = 1;
            *out_param0 = targs[0];
            return true;
        }
    }
    /* Map<K,V>.forEach takes BiConsumer<K, V> (2 params). */
    if (is_map_like(recv_qn) && targ_count >= 2) {
        if (strcmp(method_name, "forEach") == 0 || strcmp(method_name, "replaceAll") == 0 ||
            strcmp(method_name, "compute") == 0 || strcmp(method_name, "computeIfPresent") == 0 ||
            strcmp(method_name, "merge") == 0) {
            *out_arity = 2;
            *out_param0 = targs[0];
            *out_param1 = targs[1];
            return true;
        }
        if (strcmp(method_name, "computeIfAbsent") == 0) {
            /* Function<K, V> — 1-arg of K. */
            *out_arity = 1;
            *out_param0 = targs[0];
            return true;
        }
    }
    /* Comparator-typed args — keep simple: Comparator<T0>.compare(T0, T0). */
    if (strcmp(method_name, "sort") == 0 && targ_count >= 1) {
        *out_arity = 2;
        *out_param0 = targs[0];
        *out_param1 = targs[0];
        return true;
    }
    return false;
}

/* When a method on a TEMPLATE receiver returns a NAMED type that is itself
 * a parametric "carrier" (Stream, Iterator, Optional, …), preserve the
 * receiver's element type so chained lambda inference keeps working.
 *
 * This is the fix for `xs.stream().filter(x -> x.foo())` losing track of
 * String inside the filter lambda — without propagation, stream() would
 * return bare NAMED(Stream) with no template args, and the SAM binder
 * couldn't substitute T0. */
static const CBMType *propagate_template(CBMArena *a, const char *recv_qn, const char *method_name,
                                         const CBMType *const *recv_targs, int recv_targ_count,
                                         const CBMType *return_t) {
    if (!return_t || return_t->kind != CBM_TYPE_NAMED)
        return return_t;
    if (recv_targ_count <= 0 || !recv_targs)
        return return_t;
    const char *ret_qn = return_t->data.named.qualified_name;
    if (!ret_qn)
        return return_t;

    /* Carriers that preserve T0. */
    static const char *t0_carriers[] = {
        "java.util.stream.Stream", "java.util.Iterator",   "java.util.ListIterator",
        "java.util.Spliterator",   "java.util.Optional",   "java.util.List",
        "java.util.Set",           "java.util.Collection", "java.lang.Iterable",
        "java.util.Queue",         "java.util.Deque",      NULL,
    };
    bool is_t0 = false;
    for (int i = 0; t0_carriers[i]; i++) {
        if (strcmp(t0_carriers[i], ret_qn) == 0) {
            is_t0 = true;
            break;
        }
    }
    if (is_t0) {
        const CBMType **args = (const CBMType **)cbm_arena_alloc(a, 2 * sizeof(*args));
        if (!args)
            return return_t;
        args[0] = recv_targs[0];
        args[1] = NULL;
        return cbm_type_template(a, ret_qn, args, 1);
    }

    /* Map.keySet → Set<K>, Map.values → Collection<V>, Map.entrySet → Set<Entry<K,V>>. */
    if (is_map_like(recv_qn) && recv_targ_count >= 2) {
        const CBMType **args = (const CBMType **)cbm_arena_alloc(a, 2 * sizeof(*args));
        if (!args)
            return return_t;
        if (strcmp(method_name, "keySet") == 0) {
            args[0] = recv_targs[0];
            args[1] = NULL;
            return cbm_type_template(a, "java.util.Set", args, 1);
        }
        if (strcmp(method_name, "values") == 0) {
            args[0] = recv_targs[1];
            args[1] = NULL;
            return cbm_type_template(a, "java.util.Collection", args, 1);
        }
    }
    return return_t;
}

/* Given a method-invocation node and its resolved CBMRegisteredFunc, walk
 * each lambda argument: bind its formal_parameters to the SAM's parameter
 * types (with generic substitution from the receiver's template args), then
 * resolve calls inside the lambda body against the freshly-bound scope.
 *
 * Returns a bitmask of arg indices that were handled here so the generic
 * walker can skip them. */
static uint32_t bind_lambda_args(JavaLSPContext *ctx, TSNode call_node,
                                 const CBMRegisteredFunc *resolved, const CBMType *recv_type) {
    uint32_t handled_mask = 0;
    TSNode args_node = ts_node_child_by_field_name(call_node, "arguments", 9);
    if (ts_node_is_null(args_node))
        return handled_mask;
    const CBMType *const *param_types = NULL;
    if (resolved && resolved->signature && resolved->signature->kind == CBM_TYPE_FUNC) {
        param_types = resolved->signature->data.func.param_types;
    }
    /* param_types is NULL-terminated with the DECLARED param count — the call
     * site may pass MORE arguments (overload mismatch, varargs). Indexing by
     * the raw argument index read past the terminator and dereferenced
     * whatever followed in the arena (elasticsearch SIGSEGV; same OOB family
     * as #427). Bound every access by the array's own length. */
    int param_type_count = 0;
    if (param_types) {
        while (param_types[param_type_count]) {
            param_type_count++;
        }
    }
    /* Even without registry param_types, the heuristic (recv_qn + method_name
     * → arg shape) often pins the lambda type — that's the path that
     * handles `xs.forEach(x -> ...)` and `xs.stream().filter(x -> ...)`
     * given that stdlib registrations don't model arg types. */

    /* Gather receiver template args for substitution. */
    const CBMType *const *recv_targs = NULL;
    int recv_targ_count = 0;
    const char *recv_qn = NULL;
    if (recv_type && recv_type->kind == CBM_TYPE_TEMPLATE) {
        recv_targs = recv_type->data.template_type.template_args;
        recv_targ_count = recv_type->data.template_type.arg_count;
        recv_qn = recv_type->data.template_type.template_name;
    } else if (recv_type && recv_type->kind == CBM_TYPE_NAMED) {
        recv_qn = recv_type->data.named.qualified_name;
    }

    /* Method name (for heuristic). */
    TSNode mname_node = ts_node_child_by_field_name(call_node, "name", 4);
    char *mname = ts_node_is_null(mname_node) ? NULL : java_node_text(ctx, mname_node);

    uint32_t n = ts_node_named_child_count(args_node);
    for (uint32_t i = 0; i < n && i < 32; i++) {
        TSNode arg = ts_node_named_child(args_node, i);
        const char *kind = ts_node_type(arg);
        if (strcmp(kind, "lambda_expression") != 0)
            continue;

        /* First try registry-driven SAM inference. */
        const CBMType *expected =
            (param_types && i < (uint32_t)param_type_count) ? param_types[i] : NULL;
        if (!expected && recv_qn && mname && recv_targ_count > 0) {
            /* Heuristic path: bind lambda directly using receiver template
             * args + recognized method name, skipping the SAM table. */
            int h_arity = 0;
            const CBMType *h_p0 = NULL;
            const CBMType *h_p1 = NULL;
            if (method_implies_lambda_args(recv_qn, mname, recv_targs, recv_targ_count, &h_arity,
                                           &h_p0, &h_p1)) {
                TSNode params_node = ts_node_child_by_field_name(arg, "parameters", 10);
                TSNode body_node = ts_node_child_by_field_name(arg, "body", 4);
                if (!ts_node_is_null(body_node)) {
                    CBMScope *saved = ctx->current_scope;
                    ctx->current_scope = cbm_scope_push(ctx->arena, saved);

                    if (!ts_node_is_null(params_node)) {
                        const char *pn_kind = ts_node_type(params_node);
                        if (strcmp(pn_kind, "identifier") == 0) {
                            char *pname = java_node_text(ctx, params_node);
                            if (pname)
                                cbm_scope_bind(ctx->current_scope, pname, h_p0);
                        } else if (strcmp(pn_kind, "inferred_parameters") == 0 ||
                                   strcmp(pn_kind, "formal_parameters") == 0) {
                            uint32_t pc = ts_node_named_child_count(params_node);
                            int idx = 0;
                            for (uint32_t pi = 0; pi < pc; pi++) {
                                TSNode p = ts_node_named_child(params_node, pi);
                                const char *pk = ts_node_type(p);
                                char *pname = NULL;
                                const CBMType *pt = (idx == 0) ? h_p0 : h_p1;
                                if (strcmp(pk, "identifier") == 0) {
                                    pname = java_node_text(ctx, p);
                                } else if (strcmp(pk, "formal_parameter") == 0) {
                                    TSNode pnname = ts_node_child_by_field_name(p, "name", 4);
                                    TSNode pntype = ts_node_child_by_field_name(p, "type", 4);
                                    if (!ts_node_is_null(pnname))
                                        pname = java_node_text(ctx, pnname);
                                    if (!ts_node_is_null(pntype)) {
                                        pt = java_parse_type_node(ctx, pntype);
                                    }
                                }
                                if (pname) {
                                    cbm_scope_bind(ctx->current_scope, pname,
                                                   pt ? pt : cbm_type_unknown());
                                    idx++;
                                }
                            }
                        }
                    }
                    java_walk_value(ctx, body_node);
                    ctx->current_scope = saved;
                    handled_mask |= ((uint32_t)1u << i);
                }
                continue;
            }
        }
        if (!expected)
            continue;

        /* Strip TEMPLATE wrapper to find the FI QN + per-call template
         * args. Note: the FI's own template args may be type variables
         * that need substitution from the receiver. */
        const char *fi_qn = NULL;
        const CBMType *const *fi_targs = NULL;
        int fi_targ_count = 0;
        if (expected->kind == CBM_TYPE_NAMED) {
            fi_qn = expected->data.named.qualified_name;
        } else if (expected->kind == CBM_TYPE_TEMPLATE) {
            fi_qn = expected->data.template_type.template_name;
            fi_targs = expected->data.template_type.template_args;
            fi_targ_count = expected->data.template_type.arg_count;
        }
        if (!fi_qn)
            continue;
        const JavaSAMSpec *sam = find_sam(fi_qn);
        if (!sam)
            continue;

        /* If the FI's targs are type-variables (TYPE_PARAM kind) referring to
         * the receiver's parameters, substitute them. We use the shape: when
         * the receiver is e.g. List<String> and the method signature has
         * Predicate<E>, the FI's E maps to receiver's E = String. The
         * registry's stdlib doesn't carry that link explicitly — so we
         * apply a heuristic: if receiver has 1 template arg and the FI has
         * a single targ that's a TYPE_PARAM, substitute receiver's targ[0].
         * For Map<K,V>-like receivers the right substitution depends on
         * the SAM context (forEach uses (K,V)) — we handle the few common
         * cases below. */
        const CBMType *resolved_fi_targs[8] = {0};
        int resolved_count = fi_targ_count;
        for (int j = 0; j < fi_targ_count && j < 8; j++) {
            resolved_fi_targs[j] = fi_targs[j];
        }
        /* When the FI was passed without explicit targs, fall back to the
         * receiver's first template arg as a heuristic single-T substitution. */
        if (fi_targ_count == 0 && recv_targ_count > 0 &&
            (sam->arity == 1 || strcmp(sam->qn, "java.util.function.BiFunction") == 0 ||
             strcmp(sam->qn, "java.util.function.BiConsumer") == 0)) {
            resolved_fi_targs[0] = recv_targs[0];
            resolved_count = 1;
            if (sam->arity == 2 && recv_targ_count >= 2) {
                resolved_fi_targs[1] = recv_targs[1];
                resolved_count = 2;
            }
        }

        /* Find the lambda's parameter list. tree-sitter exposes
         * `parameters` field for inferred-formal_parameters or a single
         * identifier shorthand `x -> body`. */
        TSNode params_node = ts_node_child_by_field_name(arg, "parameters", 10);

        /* Find the body. */
        TSNode body_node = ts_node_child_by_field_name(arg, "body", 4);
        if (ts_node_is_null(body_node))
            continue;

        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);

        if (!ts_node_is_null(params_node)) {
            const char *pn_kind = ts_node_type(params_node);
            if (strcmp(pn_kind, "identifier") == 0) {
                /* Shorthand `x -> body` */
                char *pname = java_node_text(ctx, params_node);
                if (pname) {
                    const CBMType *pt =
                        sam_param_type(ctx->arena, fi_qn, 0, resolved_fi_targs, resolved_count);
                    cbm_scope_bind(ctx->current_scope, pname, pt);
                }
            } else if (strcmp(pn_kind, "inferred_parameters") == 0 ||
                       strcmp(pn_kind, "formal_parameters") == 0) {
                uint32_t pc = ts_node_named_child_count(params_node);
                int idx = 0;
                for (uint32_t pi = 0; pi < pc; pi++) {
                    TSNode p = ts_node_named_child(params_node, pi);
                    const char *pk = ts_node_type(p);
                    char *pname = NULL;
                    const CBMType *pt = NULL;
                    if (strcmp(pk, "identifier") == 0) {
                        pname = java_node_text(ctx, p);
                        pt = sam_param_type(ctx->arena, fi_qn, idx, resolved_fi_targs,
                                            resolved_count);
                    } else if (strcmp(pk, "formal_parameter") == 0) {
                        TSNode pnname = ts_node_child_by_field_name(p, "name", 4);
                        TSNode pntype = ts_node_child_by_field_name(p, "type", 4);
                        if (!ts_node_is_null(pnname))
                            pname = java_node_text(ctx, pnname);
                        if (!ts_node_is_null(pntype))
                            pt = java_parse_type_node(ctx, pntype);
                        else
                            pt = sam_param_type(ctx->arena, fi_qn, idx, resolved_fi_targs,
                                                resolved_count);
                    }
                    if (pname) {
                        cbm_scope_bind(ctx->current_scope, pname, pt ? pt : cbm_type_unknown());
                        idx++;
                    }
                }
            }
        }

        /* Walk the body in this enriched scope. */
        java_walk_value(ctx, body_node);

        ctx->current_scope = saved;
        handled_mask |= ((uint32_t)1u << i);
    }
    return handled_mask;
}

/* Resolve a method reference (Class::method or instance::method) to a
 * concrete callee, using the surrounding SAM context for arg-count.
 *
 * Emits a CBMResolvedCall edge for the referenced method when we can pin
 * down the receiver type. Otherwise emits an unresolved diagnostic. */
static void resolve_method_reference(JavaLSPContext *ctx, TSNode mref,
                                     const CBMRegisteredFunc *outer_resolved, int arg_index,
                                     const CBMType *recv_type) {
    if (ts_node_is_null(mref))
        return;
    /* method_reference shape: lhs `::` name. tree-sitter-java exposes the
     * LHS as a named child; the method-name token may be a named identifier
     * OR an unnamed `new` keyword (for constructor references like
     * `StringBuilder::new`). Handle both. */
    uint32_t nc_named = ts_node_named_child_count(mref);
    if (nc_named < 1)
        return;
    TSNode lhs = ts_node_named_child(mref, 0);

    /* Try the last named child first; if it's the same as the LHS (only one
     * named child total), we have a constructor ref where `new` is unnamed. */
    char *mname = NULL;
    TSNode name_node = {0};
    if (nc_named >= 2) {
        name_node = ts_node_named_child(mref, nc_named - 1);
        mname = java_node_text(ctx, name_node);
    }
    if (!mname || !mname[0]) {
        /* Fall back to scanning all (named + unnamed) children for the token
         * after `::`. */
        uint32_t total = ts_node_child_count(mref);
        for (uint32_t i = 0; i < total; i++) {
            TSNode c = ts_node_child(mref, i);
            const char *ck = ts_node_type(c);
            if (strcmp(ck, "new") == 0) {
                mname = "new";
                /* Usage extraction represents `Type::new` by its type leaf,
                 * because `new` is an unnamed grammar token. Keep the LSP
                 * occurrence on that same leaf so the two passes join. */
                name_node = lhs;
                break;
            }
            if (strcmp(ck, "identifier") == 0) {
                /* Skip if it's the LHS. */
                if (ts_node_eq(c, lhs))
                    continue;
                mname = java_node_text(ctx, c);
                if (mname && mname[0]) {
                    name_node = c;
                    break;
                }
            }
        }
    }
    if (!mname || !mname[0])
        return;

    /* Determine arity: from the SAM of the outer call's expected param. */
    int sam_arity = -1;
    if (outer_resolved && outer_resolved->signature &&
        outer_resolved->signature->kind == CBM_TYPE_FUNC &&
        outer_resolved->signature->data.func.param_types) {
        /* param_types is NULL-terminated with the DECLARED count; arg_index is
         * the CALL-SITE index, which can exceed it (overload mismatch,
         * varargs) — indexing past the terminator dereferences arena garbage
         * (same OOB family as #427 / bind_lambda_args). */
        const CBMType *const *pts = outer_resolved->signature->data.func.param_types;
        int ptc = 0;
        while (pts[ptc]) {
            ptc++;
        }
        const CBMType *expected = (arg_index >= 0 && arg_index < ptc) ? pts[arg_index] : NULL;
        if (expected) {
            const char *fi_qn = NULL;
            if (expected->kind == CBM_TYPE_NAMED)
                fi_qn = expected->data.named.qualified_name;
            else if (expected->kind == CBM_TYPE_TEMPLATE)
                fi_qn = expected->data.template_type.template_name;
            const JavaSAMSpec *sam = find_sam(fi_qn);
            if (sam)
                sam_arity = sam->arity;
        }
    }
    (void)recv_type;

    /* Try to resolve the LHS as a type or expression. */
    const CBMType *lhs_t = NULL;
    const char *lhs_kind = ts_node_type(lhs);
    bool lhs_is_type =
        (strcmp(lhs_kind, "type_identifier") == 0 ||
         strcmp(lhs_kind, "scoped_type_identifier") == 0 || strcmp(lhs_kind, "generic_type") == 0);
    const char *type_qn = NULL;
    if (lhs_is_type) {
        char *txt = java_node_text(ctx, lhs);
        if (txt)
            type_qn = java_resolve_type_name(ctx, strip_generics(ctx->arena, txt));
        if (!type_qn && txt)
            type_qn = txt;
    } else {
        lhs_t = java_eval_expr_type(ctx, lhs);
        if (lhs_t && lhs_t->kind == CBM_TYPE_NAMED)
            type_qn = lhs_t->data.named.qualified_name;
        else if (lhs_t && lhs_t->kind == CBM_TYPE_TEMPLATE)
            type_qn = lhs_t->data.template_type.template_name;
    }
    if (!type_qn) {
        java_emit_unresolved_reference_at(ctx, mname, "method_reference_unknown_lhs", name_node);
        java_emit_outside(ctx, java_type_spelled_by(ctx, lhs),
                          strcmp(mname, "new") == 0 ? NULL : mname);
        return;
    }

    /* Constructor reference: ClassName::new */
    if (strcmp(mname, "new") == 0) {
        const char *short_name = strrchr(type_qn, '.');
        short_name = short_name ? short_name + 1 : type_qn;
        const CBMRegisteredFunc *cf =
            cbm_registry_lookup_method(ctx->registry, type_qn, short_name);
        /* A constructor reference is precise only when a concrete constructor
         * callable exists in the registry. Never relabel the class node itself
         * as a callable target; if the constructor is absent/unmaterialized,
         * the usage pass will retain the type occurrence as ordinary USAGE. */
        if (cf && cf->qualified_name) {
            java_emit_resolved_reference_at(ctx, cf->qualified_name, "lsp_method_ref_ctor", 0.90f,
                                            name_node);
        } else {
            java_emit_unresolved_reference_at(
                ctx, type_qn, "method_reference_constructor_not_materialized", name_node);
            java_emit_outside(ctx, type_qn, NULL);
        }
        return;
    }

    int try_arity = sam_arity >= 0 ? sam_arity : -1;
    /* If LHS is a type and the referenced method is non-static (instance
     * method ref like String::length), the SAM passes the instance as the
     * first arg, so the method-side takes (sam_arity - 1) args. We try both
     * possibilities and accept the first match. */
    const CBMRegisteredFunc *m = NULL;
    if (try_arity >= 0) {
        m = java_lookup_method(ctx, type_qn, mname, try_arity);
        if (!m && try_arity > 0 && lhs_is_type) {
            m = java_lookup_method(ctx, type_qn, mname, try_arity - 1);
        }
    }
    if (!m)
        m = java_lookup_method(ctx, type_qn, mname, 0);
    if (m) {
        java_emit_resolved_reference_at(ctx, m->qualified_name, "lsp_method_ref", 0.90f, name_node);
    } else {
        java_emit_unresolved_reference_at(ctx,
                                          cbm_arena_sprintf(ctx->arena, "%s.%s", type_qn, mname),
                                          "method_reference_no_match", name_node);
        java_emit_outside(ctx, type_qn, mname);
    }
}

/* Resolve any method-reference args of a method call. */
static uint32_t bind_method_ref_args(JavaLSPContext *ctx, TSNode call_node,
                                     const CBMRegisteredFunc *resolved, const CBMType *recv_type) {
    uint32_t handled = 0;
    if (!resolved)
        return handled;
    TSNode args_node = ts_node_child_by_field_name(call_node, "arguments", 9);
    if (ts_node_is_null(args_node))
        return handled;
    uint32_t n = ts_node_named_child_count(args_node);
    for (uint32_t i = 0; i < n && i < 32; i++) {
        TSNode arg = ts_node_named_child(args_node, i);
        if (strcmp(ts_node_type(arg), "method_reference") != 0)
            continue;
        resolve_method_reference(ctx, arg, resolved, (int)i, recv_type);
        java_note_reference(ctx, arg);
        handled |= ((uint32_t)1u << i);
    }
    return handled;
}

/* Lookup the method that a method_invocation node resolves to. Returns
 * NULL if the receiver type is unknown. Used by bind_lambda_args /
 * bind_method_ref_args before re-walking arguments — we need the resolved
 * method to know the SAM-typed parameter slot. */
static const CBMRegisteredFunc *lookup_method_for_call(JavaLSPContext *ctx, TSNode call,
                                                       const CBMType **out_recv_type) {
    if (out_recv_type)
        *out_recv_type = NULL;
    TSNode obj = ts_node_child_by_field_name(call, "object", 6);
    TSNode name_node = ts_node_child_by_field_name(call, "name", 4);
    if (ts_node_is_null(name_node))
        return NULL;
    char *mname = java_node_text(ctx, name_node);
    if (!mname)
        return NULL;
    int arity = count_call_args(call);

    if (ts_node_is_null(obj)) {
        if (ctx->enclosing_class_qn) {
            return java_lookup_method(ctx, ctx->enclosing_class_qn, mname, arity);
        }
        return NULL;
    }
    if (strcmp(ts_node_type(obj), "super") == 0) {
        const char *sq = ctx->enclosing_super_qn ? ctx->enclosing_super_qn : "java.lang.Object";
        return java_lookup_method(ctx, sq, mname, arity);
    }
    if (strcmp(ts_node_type(obj), "this") == 0) {
        if (ctx->enclosing_class_qn) {
            return java_lookup_method(ctx, ctx->enclosing_class_qn, mname, arity);
        }
        return NULL;
    }
    /* Static call via class name. */
    if (strcmp(ts_node_type(obj), "identifier") == 0) {
        char *oname = java_node_text(ctx, obj);
        if (oname && cbm_type_is_unknown(cbm_scope_lookup(ctx->current_scope, oname))) {
            const char *cls_qn = java_resolve_type_name(ctx, oname);
            if (cls_qn) {
                const CBMRegisteredFunc *f = java_lookup_method(ctx, cls_qn, mname, arity);
                if (f)
                    return f;
            }
        }
    }
    /* Instance dispatch. */
    const CBMType *recv = java_eval_expr_type(ctx, obj);
    if (out_recv_type)
        *out_recv_type = recv;
    const char *recv_qn = NULL;
    if (recv && recv->kind == CBM_TYPE_NAMED)
        recv_qn = recv->data.named.qualified_name;
    else if (recv && recv->kind == CBM_TYPE_TEMPLATE)
        recv_qn = recv->data.template_type.template_name;
    if (recv_qn)
        return java_lookup_method(ctx, recv_qn, mname, arity);
    return NULL;
}

/* Walk every node beneath `node`, calling resolve_method_call on each
 * method_invocation / object_creation_expression and recursing into block
 * children with proper scope handling. */
static void java_resolve_calls_in_node_inner(JavaLSPContext *ctx, TSNode node);

/* Depth-guarded entry: the AST walk recurses per nesting level and crashed
 * with a stack overflow on pathologically nested real-world sources
 * (elasticsearch, SIGSEGV in bind_lambda_args under hundreds of recursive
 * java_resolve_calls_in_node frames). Past the cap the subtree is skipped —
 * its calls stay unresolved, which is graceful degradation, not a crash. */
static void java_resolve_calls_in_node(JavaLSPContext *ctx, TSNode node) {
    if (ctx->walk_depth >= JAVA_LSP_MAX_WALK_DEPTH) {
        return;
    }
    ctx->walk_depth++;
    java_resolve_calls_in_node_inner(ctx, node);
    ctx->walk_depth--;
}

/* The parameters of a lambda whose target type is not known are still names of
 * its own, no fields of the class. */
static void java_bind_lambda_names(JavaLSPContext *ctx, TSNode lambda) {
    TSNode params = ts_node_child_by_field_name(lambda, "parameters", 10);
    if (ts_node_is_null(params)) {
        return;
    }
    ctx->current_scope = cbm_scope_push(ctx->arena, ctx->current_scope);
    bool one = strcmp(ts_node_type(params), "identifier") == 0;
    uint32_t n = one ? 1 : ts_node_named_child_count(params);
    for (uint32_t i = 0; i < n; i++) {
        TSNode p = one ? params : ts_node_named_child(params, i);
        TSNode name = strcmp(ts_node_type(p), "identifier") == 0
                          ? p
                          : ts_node_child_by_field_name(p, "name", 4);
        char *text = ts_node_is_null(name) ? NULL : java_node_text(ctx, name);
        if (text && !cbm_scope_contains(ctx->current_scope, text)) {
            cbm_scope_bind(ctx->current_scope, text, cbm_type_unknown());
        }
    }
}

/* Bind the variable of `x instanceof A a`, `case A a` or `case R(A a)`. */
static void java_bind_pattern(JavaLSPContext *ctx, TSNode node, const char *kind) {
    TSNode type = {0};
    TSNode name = {0};
    if (strcmp(kind, "instanceof_expression") == 0) {
        type = ts_node_child_by_field_name(node, "right", 5);
        name = ts_node_child_by_field_name(node, "name", 4);
    } else if (strcmp(kind, "type_pattern") == 0 || strcmp(kind, "record_pattern_component") == 0) {
        uint32_t n = ts_node_named_child_count(node);
        type = n >= 2 ? ts_node_named_child(node, n - 2) : type;
        name = n >= 2 ? ts_node_named_child(node, n - 1) : name;
    }
    char *text = ts_node_is_null(name) || strcmp(ts_node_type(name), "identifier") != 0
                     ? NULL
                     : java_node_text(ctx, name);
    if (text) {
        char *spelled = ts_node_is_null(type) ? NULL : java_node_text(ctx, type);
        bool known = spelled && strcmp(spelled, "var") != 0;
        cbm_scope_bind(ctx->current_scope, text,
                       known ? java_parse_type_node(ctx, type) : cbm_type_unknown());
    }
}

static TSNode java_without_parentheses(TSNode node) {
    while (!ts_node_is_null(node) && strcmp(ts_node_type(node), "parenthesized_expression") == 0) {
        node = ts_node_named_child(node, 0);
    }
    return node;
}

static bool java_mentions_pattern(JavaLSPContext *ctx, TSNode node) {
    char *text = ts_node_is_null(node) ? NULL : java_node_text(ctx, node);
    return text && strstr(text, "instanceof");
}

static bool java_has_operator(JavaLSPContext *ctx, TSNode node, const char *kind,
                              const char *operator) {
    if (ts_node_is_null(node) || strcmp(ts_node_type(node), kind) != 0) {
        return false;
    }
    TSNode op = ts_node_child_by_field_name(node, "operator", 8);
    char *text = ts_node_is_null(op) ? NULL : java_node_text(ctx, op);
    return text && strcmp(text, operator) == 0;
}

/* Whether the variables of a pattern in the condition of `if` are gone after it.
 * `if (!(o instanceof A a)) return;` leaves a behind, also as a part of `||`. */
static bool java_pattern_ends_with_if(JavaLSPContext *ctx, TSNode node) {
    static const char *const jumps[] = {"return_statement", "throw_statement", "break_statement",
                                        "continue_statement", NULL};
    TSNode last = ts_node_child_by_field_name(node, "consequence", 11);
    while (!ts_node_is_null(last) && strcmp(ts_node_type(last), "block") == 0 &&
           ts_node_named_child_count(last) > 0) {
        last = ts_node_named_child(last, ts_node_named_child_count(last) - 1);
    }
    if (ts_node_is_null(last) || !java_is_one_of(ts_node_type(last), jumps)) {
        return true;
    }
    TSNode part = java_without_parentheses(ts_node_child_by_field_name(node, "condition", 9));
    while (!ts_node_is_null(part)) {
        bool either = java_has_operator(ctx, part, "binary_expression", "||");
        TSNode one =
            either ? java_without_parentheses(ts_node_child_by_field_name(part, "right", 5)) : part;
        if (java_has_operator(ctx, one, "unary_expression", "!") &&
            java_mentions_pattern(ctx, one)) {
            return false;
        }
        if (!either) {
            break;
        }
        part = java_without_parentheses(ts_node_child_by_field_name(part, "left", 4));
    }
    return true;
}

/* In the body of `new Base() {...}`, or of a class declared inside a method, a
 * bare name may come from its parent. */
static void java_enter_inner_class(JavaLSPContext *ctx, TSNode body) {
    TSNode decl = ts_node_parent(body);
    const char *kind = ts_node_is_null(decl) ? "" : ts_node_type(decl);
    const char *base = NULL;
    if (strcmp(kind, "object_creation_expression") == 0) {
        const CBMType *t = eval_object_creation(ctx, decl);
        base = t && t->kind == CBM_TYPE_NAMED      ? t->data.named.qualified_name
               : t && t->kind == CBM_TYPE_TEMPLATE ? t->data.template_type.template_name
                                                   : NULL;
    } else if (strcmp(kind, "class_declaration") == 0) {
        base = class_super_qn(ctx, decl);
    }
    /* Deeper than JAVA_MAX_INNER_BASES: the names of that parent are left out. */
    if (base && !java_is_jdk_name(base) && ctx->inner_base_count < JAVA_MAX_INNER_BASES) {
        ctx->inner_bases[ctx->inner_base_count++] = base;
    }
}

static void java_resolve_calls_in_node_inner(JavaLSPContext *ctx, TSNode node) {
    if (ts_node_is_null(node))
        return;
    const char *kind = ts_node_type(node);

    /* Standalone method_reference (e.g. `return StringBuilder::new;` or
     * `Function<X, Y> f = X::method;`): without an enclosing method call
     * the SAM-context-driven path doesn't fire, so resolve the reference
     * directly using its lhs + name. */
    if (strcmp(kind, "method_reference") == 0) {
        resolve_method_reference(ctx, node, NULL, 0, NULL);
        /* The LHS is already evaluated by resolve_method_reference: its uses only. */
        java_note_reference(ctx, node);
        return;
    }

    if (strcmp(kind, "method_invocation") == 0) {
        int first_resolution = ctx->resolved_calls ? ctx->resolved_calls->count : -1;
        resolve_method_call(ctx, node);
        /* Raw CALL extraction records the full method_invocation span. Stamp
         * the semantic record with that identical occurrence so two calls to
         * the same method name in one caller retain receiver identity at the
         * pipeline join (for example alpha.handle(); beta.handle();). */
        java_stamp_resolved_site(ctx, first_resolution, node);

        /* Lambda / method-reference args: re-walk with the SAM-bound scope.
         * This is the central piece that turns chained streams + forEach
         * + map / filter into resolved edges inside the lambda body. */
        const CBMType *recv_type = NULL;
        const CBMRegisteredFunc *outer = lookup_method_for_call(ctx, node, &recv_type);
        if (outer) {
            uint32_t lambda_handled = bind_lambda_args(ctx, node, outer, recv_type);
            uint32_t mref_handled = bind_method_ref_args(ctx, node, outer, recv_type);
            uint32_t handled = lambda_handled | mref_handled;
            if (handled) {
                /* Walk only non-handled children of the method_invocation;
                 * the handled lambda/method-ref args were walked above with
                 * the SAM-bound scope. */
                TSNode args_node = ts_node_child_by_field_name(node, "arguments", 9);
                /* Walk receiver expression. */
                TSNode obj = ts_node_child_by_field_name(node, "object", 6);
                if (!ts_node_is_null(obj))
                    java_walk_value(ctx, obj);
                if (!ts_node_is_null(args_node)) {
                    uint32_t n = ts_node_named_child_count(args_node);
                    for (uint32_t i = 0; i < n; i++) {
                        if (handled & ((uint32_t)1u << i))
                            continue;
                        java_walk_value(ctx, ts_node_named_child(args_node, i));
                    }
                }
                return;
            }
        }
    } else if (strcmp(kind, "object_creation_expression") == 0) {
        /* Resolve constructor as a method. */
        int first_resolution = ctx->resolved_calls ? ctx->resolved_calls->count : -1;
        TSNode type_node = ts_node_child_by_field_name(node, "type", 4);
        if (!ts_node_is_null(type_node)) {
            const CBMType *t = java_parse_type_node(ctx, type_node);
            const char *qn = NULL;
            if (t && t->kind == CBM_TYPE_NAMED)
                qn = t->data.named.qualified_name;
            else if (t && t->kind == CBM_TYPE_TEMPLATE)
                qn = t->data.template_type.template_name;
            if (qn) {
                int arity = count_call_args(node);
                /* Constructor short name is the class's short name. */
                const char *short_name = strrchr(qn, '.');
                short_name = short_name ? short_name + 1 : qn;
                const CBMRegisteredFunc *cf =
                    cbm_registry_lookup_method_by_args(ctx->registry, qn, short_name, arity);
                if (!cf)
                    cf = cbm_registry_lookup_method(ctx->registry, qn, short_name);
                if (cf) {
                    java_emit_resolved(ctx, cf->qualified_name, "lsp_constructor", 0.95f);
                } else if (!cbm_registry_lookup_type(ctx->registry, qn) &&
                           java_receiver_is_external(ctx, qn)) {
                    /* `new` of a library type, like a call on one: no project
                     * class of the same short name is its target. The callee is
                     * the type itself, as for a synthesized constructor. */
                    java_emit_resolved(ctx, qn, "lsp_external", 0.90f);
                    java_emit_twins(ctx, qn, java_call_form(NULL));
                } else {
                    /* No explicit constructor in the registry, so there is no
                     * `Class.Class` ctor node to point at. Resolve the `new Foo()`
                     * call to the Foo CLASS node (`qn`) instead: its short name
                     * equals the textual callee_name ("Foo"), so the pipeline
                     * join matches, and the class node always exists, so a CALLS
                     * edge forms carrying the strategy. */
                    java_emit_resolved(ctx, qn, "lsp_constructor_synth", 0.85f);
                    java_emit_outside(ctx, qn, NULL);
                }
            }
        }
        java_stamp_resolved_site(ctx, first_resolution, node);
    }

    /* catch_clause: push a fresh scope so the bound exception variable is
     * not visible past the catch body. */
    if (strcmp(kind, "catch_clause") == 0) {
        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);
        java_process_statement(ctx, node);
        uint32_t n = ts_node_named_child_count(node);
        for (uint32_t i = 0; i < n; i++) {
            TSNode c = ts_node_named_child(node, i);
            java_resolve_calls_in_node(ctx, c);
        }
        ctx->current_scope = saved;
        return;
    }

    /* A method of an anonymous class or of an enum constant: its parameters
     * hide the variables around it. */
    if (strcmp(kind, "method_declaration") == 0) {
        CBMScope *saved = ctx->current_scope;
        ctx->current_scope = cbm_scope_push(ctx->arena, saved);
        java_bind_params(ctx, node);
        java_note_header(ctx, node);
        java_resolve_calls_in_node(ctx, ts_node_child_by_field_name(node, "body", 4));
        ctx->current_scope = saved;
        return;
    }

    /* Mutate scope on local var decl / enhanced for / etc. */
    java_process_statement(ctx, node);

    /* Don't double-walk blocks (process_block handles its own scope). */
    if (strcmp(kind, "block") == 0)
        return;

    CBMScope *saved_scope = ctx->current_scope;
    TSNode saved_subject = ctx->switch_subject;
    int saved_bases = ctx->inner_base_count;
    java_bind_pattern(ctx, node, kind);
    bool pattern_if = strcmp(kind, "if_statement") == 0 &&
                      java_mentions_pattern(ctx, ts_node_child_by_field_name(node, "condition", 9));
    bool own_scope =
        pattern_if || strcmp(kind, "switch_rule") == 0 || strcmp(kind, "class_body") == 0;
    if (own_scope) {
        ctx->current_scope = cbm_scope_push(ctx->arena, saved_scope);
    }
    if (strcmp(kind, "class_body") == 0) { /* its fields hide the variables around it */
        for (uint32_t i = 0; i < ts_node_named_child_count(node); i++) {
            TSNode c = ts_node_named_child(node, i);
            if (strcmp(ts_node_type(c), "field_declaration") == 0) {
                process_field_decl(ctx, c);
            }
        }
        java_enter_inner_class(ctx, node);
    }
    if (java_notes_uses(ctx)) {
        if (strcmp(kind, "switch_expression") == 0) {
            ctx->switch_subject = ts_node_child_by_field_name(node, "condition", 9);
        } else if (strcmp(kind, "lambda_expression") == 0) {
            java_bind_lambda_names(ctx, node);
        }
        if (java_note_uses(ctx, node, kind)) {
            return;
        }
    }
    uint32_t n = ts_node_named_child_count(node);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(node, i);
        java_resolve_calls_in_node(ctx, c);
    }
    ctx->switch_subject = saved_subject;
    ctx->inner_base_count = saved_bases;
    if (pattern_if ? java_pattern_ends_with_if(ctx, node)
                   : own_scope || strcmp(kind, "lambda_expression") == 0) {
        ctx->current_scope = saved_scope;
    }
}

/* ── File-defs registration ───────────────────────────────────────── */

/* Parse a comma-separated list at the outermost generic level of `text`.
 * `text` is the substring INSIDE the angle brackets, e.g. for
 * "Map<String, List<Integer>>" the caller would pass "String, List<Integer>".
 *
 * Returns a NULL-terminated array of arena-allocated substrings; sets
 * *out_count to the number of args. */
static const char **split_generic_args(CBMArena *a, const char *inside, int *out_count) {
    *out_count = 0;
    if (!inside || !inside[0])
        return NULL;
    const char *args[16];
    int count = 0;
    int depth = 0;
    const char *seg_start = inside;
    for (const char *p = inside; *p; p++) {
        if (*p == '<')
            depth++;
        else if (*p == '>')
            depth--;
        else if (*p == ',' && depth == 0) {
            /* trim leading whitespace from seg_start */
            while (seg_start < p && (*seg_start == ' ' || *seg_start == '\t'))
                seg_start++;
            const char *seg_end = p;
            while (seg_end > seg_start && (seg_end[-1] == ' ' || seg_end[-1] == '\t'))
                seg_end--;
            if (count < 16 && seg_end > seg_start) {
                args[count++] = cbm_arena_strndup(a, seg_start, (size_t)(seg_end - seg_start));
            }
            seg_start = p + 1;
        }
    }
    /* last segment */
    while (*seg_start == ' ' || *seg_start == '\t')
        seg_start++;
    const char *seg_end = inside + strlen(inside);
    while (seg_end > seg_start && (seg_end[-1] == ' ' || seg_end[-1] == '\t'))
        seg_end--;
    if (count < 16 && seg_end > seg_start) {
        args[count++] = cbm_arena_strndup(a, seg_start, (size_t)(seg_end - seg_start));
    }
    if (count == 0)
        return NULL;
    const char **result = (const char **)cbm_arena_alloc(a, (size_t)(count + 1) * sizeof(*result));
    for (int i = 0; i < count; i++)
        result[i] = args[i];
    result[count] = NULL;
    *out_count = count;
    return result;
}

/* Parse a type-text into a CBMType, with full inner-class qualification.
 * `parent_class` is the QN of the enclosing class (NULL at file scope), used
 * to qualify unqualified inner-class references. `reg` is consulted to
 * confirm matches before committing to a candidate QN.
 *
 * Preserves generic template arguments: "Consumer<String>" parses to a
 * TEMPLATE("java.util.function.Consumer", [String]) so the SAM-binder
 * downstream can substitute the lambda's parameter type correctly. */
static const CBMType *parse_param_text_full(CBMArena *a, const char *text, const char *parent_class,
                                            const char *module_qn, const CBMTypeRegistry *reg) {
    if (!text)
        return cbm_type_unknown();
    int dim = 0;
    const char *no_arr = unwrap_array_text(a, text, &dim);
    const char *no_gen = strip_generics(a, no_arr);

    /* Extract the inside-of-angles for generic-arg recursion. */
    const char *gen_args_inner = NULL;
    if (no_arr) {
        const char *lt = strchr(no_arr, '<');
        if (lt) {
            /* find matching '>' at depth 0 */
            int depth = 0;
            const char *gt = NULL;
            for (const char *p = lt; *p; p++) {
                if (*p == '<')
                    depth++;
                else if (*p == '>') {
                    depth--;
                    if (depth == 0) {
                        gt = p;
                        break;
                    }
                }
            }
            if (gt && gt > lt + 1) {
                gen_args_inner = cbm_arena_strndup(a, lt + 1, (size_t)(gt - lt - 1));
            }
        }
    }

    const CBMType *base = NULL;
    if (no_gen && is_java_primitive(no_gen)) {
        base = cbm_type_builtin(a, no_gen);
    } else if (no_gen) {
        if (strchr(no_gen, '.')) {
            base = cbm_type_named(a, no_gen);
        } else {
            /* Try java.lang well-knowns. */
            for (int i = 0; JAVA_LANG_TYPES[i]; i++) {
                if (strcmp(JAVA_LANG_TYPES[i], no_gen) == 0) {
                    base = cbm_type_named(a, cbm_arena_sprintf(a, "java.lang.%s", no_gen));
                    break;
                }
            }
            /* Walk parent_class chain trying parent.X, parent.parent.X, ... */
            if (!base && parent_class && reg) {
                const char *cur = parent_class;
                while (cur) {
                    const char *cand = cbm_arena_sprintf(a, "%s.%s", cur, no_gen);
                    if (cbm_registry_lookup_type(reg, cand)) {
                        base = cbm_type_named(a, cand);
                        break;
                    }
                    const char *last_dot = strrchr(cur, '.');
                    if (!last_dot)
                        break;
                    cur = cbm_arena_strndup(a, cur, (size_t)(last_dot - cur));
                }
            }
            /* Common Java-stdlib package fallback — tries java.util,
             * java.util.function, etc. so user methods declaring
             * `Consumer<String>` resolve to java.util.function.Consumer
             * even if the import wasn't threaded into this codepath. */
            if (!base && reg) {
                for (int i = 0; JAVA_FALLBACK_PACKAGES[i]; i++) {
                    const char *cand =
                        cbm_arena_sprintf(a, "%s.%s", JAVA_FALLBACK_PACKAGES[i], no_gen);
                    if (cbm_registry_lookup_type(reg, cand)) {
                        base = cbm_type_named(a, cand);
                        break;
                    }
                }
            }
            /* Fallback: module_qn.X (same package, top-level class). */
            if (!base) {
                if (module_qn && module_qn[0]) {
                    base = cbm_type_named(a, cbm_arena_sprintf(a, "%s.%s", module_qn, no_gen));
                } else {
                    base = cbm_type_named(a, no_gen);
                }
            }
        }
    }
    if (!base)
        base = cbm_type_unknown();
    /* If we extracted generic args and the base is NAMED, wrap as TEMPLATE
     * with each arg recursively parsed. */
    if (gen_args_inner && base && base->kind == CBM_TYPE_NAMED) {
        int gc = 0;
        const char **arg_strs = split_generic_args(a, gen_args_inner, &gc);
        if (arg_strs && gc > 0) {
            const CBMType **gargs =
                (const CBMType **)cbm_arena_alloc(a, (size_t)(gc + 1) * sizeof(*gargs));
            for (int i = 0; i < gc; i++) {
                gargs[i] = parse_param_text_full(a, arg_strs[i], parent_class, module_qn, reg);
            }
            gargs[gc] = NULL;
            base = cbm_type_template(a, base->data.named.qualified_name, gargs, gc);
        }
    }
    while (dim-- > 0)
        base = cbm_type_slice(a, base);
    return base;
}

/* Backwards-compatible wrapper for callers that don't know the parent_class
 * context. Used by cbm_run_java_lsp_cross. */
static const CBMType *parse_param_text(CBMArena *a, const char *text, const char *module_qn) {
    return parse_param_text_full(a, text, NULL, module_qn, NULL);
}

typedef struct {
    const char *parent_class;
    const char *module_qn;
    const CBMTypeRegistry *registry;
} JavaSignatureParseContext;

static const CBMType *java_signature_parse_type(CBMArena *arena, const char *text,
                                                void *parser_ctx) {
    const JavaSignatureParseContext *ctx = (const JavaSignatureParseContext *)parser_ctx;
    return parse_param_text_full(arena, text, ctx ? ctx->parent_class : NULL,
                                 ctx ? ctx->module_qn : NULL, ctx ? ctx->registry : NULL);
}

static void register_local_func_or_type_from_file(JavaLSPContext *ctx, CBMTypeRegistry *reg,
                                                  CBMFileResult *result) {
    CBMArena *a = ctx->arena;
    const char *module_qn = ctx->module_qn;

    /* Pass 1a: register all class/interface types WITHOUT embedded_types so
     * that subsequent base-class qualification (Pass 1b) can look them up
     * regardless of source order. */
    for (int i = 0; i < result->defs.count; i++) {
        CBMDefinition *d = &result->defs.items[i];
        if (!d->qualified_name || !d->name || !d->label)
            continue;
        if (strcmp(d->label, "Class") != 0 && strcmp(d->label, "Interface") != 0 &&
            strcmp(d->label, "Enum") != 0 && strcmp(d->label, "Type") != 0) {
            continue;
        }
        if (cbm_registry_lookup_type(reg, d->qualified_name))
            continue;
        CBMRegisteredType stub;
        memset(&stub, 0, sizeof(stub));
        stub.qualified_name = d->qualified_name;
        stub.short_name = d->name;
        stub.is_interface = (strcmp(d->label, "Interface") == 0);
        stub.namespace_qn = (ctx->package_name && ctx->package_name[0]) ? ctx->package_name
                            : (module_qn && module_qn[0])               ? module_qn
                                                                        : d->qualified_name;
        cbm_registry_add_type(reg, stub);
    }
    /* Every local type is in: from here on a type is found by name, not by a scan of
     * every registered type per definition (first registrations, as the scan). */
    if (reg->tail_arena)
        cbm_registry_index_types_into(reg, reg->tail_arena);

    /* Pass 1b: now that every local type is in the registry, walk again and
     * fill in embedded_types using the parent_class chain. We mutate the
     * registry entry in place via the type lookup (CBMRegisteredType *). */
    for (int i = 0; i < result->defs.count; i++) {
        CBMDefinition *d = &result->defs.items[i];
        if (!d->qualified_name || !d->name || !d->label)
            continue;
        if (strcmp(d->label, "Class") != 0 && strcmp(d->label, "Interface") != 0 &&
            strcmp(d->label, "Enum") != 0 && strcmp(d->label, "Type") != 0) {
            continue;
        }
        const CBMRegisteredType *existing = cbm_registry_lookup_type(reg, d->qualified_name);
        if (!existing)
            continue;
        CBMRegisteredType rt = *existing; /* Will be re-added; lookup_type returns the
                                             registry's stored copy. We instead build a
                                             local copy and let cbm_registry_add_type's
                                             de-dup not apply — but since we already
                                             added the stub in Pass 1a, we must mutate
                                             in-place. The registry exposes its arrays;
                                             do the in-place update directly. */
        (void)rt;
        /* Locate the actual entry in reg->types[] and write into it. */
        CBMRegisteredType *slot = cbm_registry_first_own_type(reg, d->qualified_name);
        if (!slot)
            continue;
        if (d->base_classes) {
            int bc_count = 0;
            while (d->base_classes[bc_count])
                bc_count++;
            if (bc_count > 0) {
                const char **emb =
                    (const char **)cbm_arena_alloc(a, (size_t)(bc_count + 1) * sizeof(*emb));
                for (int j = 0; j < bc_count; j++) {
                    const char *bc = d->base_classes[j];
                    if (!bc || !bc[0]) {
                        emb[j] = "java.lang.Object";
                        continue;
                    }
                    const char *no_gen = strip_generics(a, bc);
                    /* If the base name is unqualified, try in order:
                     *   1. java.lang well-knowns
                     *   2. parent_class.bc (and walking up its dotted parents)
                     *   3. module_qn.bc (same package)
                     * We pick the first match that exists in the registry. */
                    if (!strchr(no_gen, '.')) {
                        const char *resolved = NULL;
                        for (int k = 0; JAVA_LANG_TYPES[k]; k++) {
                            if (strcmp(JAVA_LANG_TYPES[k], no_gen) == 0) {
                                resolved = cbm_arena_sprintf(a, "java.lang.%s", no_gen);
                                break;
                            }
                        }
                        /* extract_defs only sets parent_class on Method defs,
                         * not on Class defs. Derive a parent QN from the
                         * class's own qualified_name by peeling the last
                         * segment ("test.Main.Main.Dog" → "test.Main.Main"). */
                        const char *parent_qn = d->parent_class;
                        if (!parent_qn && d->qualified_name) {
                            const char *last_dot_qn = strrchr(d->qualified_name, '.');
                            if (last_dot_qn) {
                                parent_qn =
                                    cbm_arena_strndup(a, d->qualified_name,
                                                      (size_t)(last_dot_qn - d->qualified_name));
                            }
                        }
                        if (!resolved && parent_qn) {
                            const char *cur = parent_qn;
                            while (cur && !resolved) {
                                const char *cand = cbm_arena_sprintf(a, "%s.%s", cur, no_gen);
                                if (cbm_registry_lookup_type(reg, cand)) {
                                    resolved = cand;
                                    break;
                                }
                                const char *last_dot = strrchr(cur, '.');
                                if (!last_dot)
                                    break;
                                cur = cbm_arena_strndup(a, cur, (size_t)(last_dot - cur));
                            }
                        }
                        if (!resolved && module_qn && module_qn[0]) {
                            resolved = cbm_arena_sprintf(a, "%s.%s", module_qn, no_gen);
                        }
                        emb[j] = resolved ? resolved : cbm_arena_strdup(a, no_gen);
                    } else {
                        emb[j] = cbm_arena_strdup(a, no_gen);
                    }
                }
                emb[bc_count] = NULL;
                slot->embedded_types = emb;
            }
        }
        /* JLS §8.1.4: every class without an explicit `extends` implicitly
         * extends java.lang.Object. Without this, walks like
         * `obj.toString()` on a user class fail because the inheritance
         * walk has no Object link. */
        if (!slot->embedded_types && !slot->is_interface) {
            const char **emb = (const char **)cbm_arena_alloc(a, 2 * sizeof(*emb));
            if (emb) {
                emb[0] = "java.lang.Object";
                emb[1] = NULL;
                slot->embedded_types = emb;
            }
        }
    }

    /* Field metadata is populated by the AST walk inside process_class_decl,
     * since CBMDefinition doesn't carry a per-field type for Java. See
     * register_class_field_in_registry below. */

    /* Register methods. */
    for (int i = 0; i < result->defs.count; i++) {
        CBMDefinition *d = &result->defs.items[i];
        if (!d->qualified_name || !d->name || !d->label)
            continue;
        if (strcmp(d->label, "Method") != 0 && strcmp(d->label, "Function") != 0 &&
            strcmp(d->label, "Constructor") != 0) {
            continue;
        }
        CBMRegisteredFunc rf;
        memset(&rf, 0, sizeof(rf));
        rf.qualified_name = d->qualified_name;
        rf.short_name = d->name;
        rf.min_params = -1;

        /* Build param types — qualify with parent_class chain so inner-class
         * references like `Box` inside `Main` resolve to "test.Main.Main.Box"
         * not "test.Main.Box". */
        const char *parent = d->parent_class;
        const CBMType **ptypes = NULL;
        const char **param_names = NULL;
        if (d->signature_param_types || d->signature_param_count > 0) {
            JavaSignatureParseContext parse_ctx = {
                .parent_class = parent,
                .module_qn = module_qn,
                .registry = reg,
            };
            ptypes = cbm_type_materialize_signature_params(a, d->signature_param_types,
                                                           d->signature_param_count,
                                                           java_signature_parse_type, &parse_ctx);
        } else if (!d->signature_param_types && d->signature_param_count == 0) {
            /* Compatibility for callers that still construct CBMDefinition by
             * hand.  The legacy projection is deduplicated/non-positional, so
             * it is consulted only when the counted carrier is wholly absent. */
            if (d->param_types) {
                int pc = 0;
                while (d->param_types[pc])
                    pc++;
                if (pc > 0) {
                    ptypes =
                        (const CBMType **)cbm_arena_alloc(a, (size_t)(pc + 1) * sizeof(*ptypes));
                    for (int j = 0; j < pc; j++) {
                        ptypes[j] =
                            parse_param_text_full(a, d->param_types[j], parent, module_qn, reg);
                    }
                    ptypes[pc] = NULL;
                }
            }
            param_names = d->param_names;
        }
        /* Build return types — single return only in Java. */
        const CBMType **rtypes = NULL;
        if (d->return_type && d->return_type[0]) {
            rtypes = (const CBMType **)cbm_arena_alloc(a, 2 * sizeof(*rtypes));
            rtypes[0] = parse_param_text_full(a, d->return_type, parent, module_qn, reg);
            rtypes[1] = NULL;
        } else if (d->return_types && d->return_types[0]) {
            rtypes = (const CBMType **)cbm_arena_alloc(a, 2 * sizeof(*rtypes));
            rtypes[0] = parse_param_text_full(a, d->return_types[0], parent, module_qn, reg);
            rtypes[1] = NULL;
        }
        rf.signature = cbm_type_func(a, param_names, ptypes, rtypes);
        if (d->parent_class) {
            rf.receiver_type = d->parent_class;
        }
        cbm_registry_add_func(reg, rf);
    }
}

/* ── AST-driven param-type patching ──────────────────────────────────
 *
 * extract_defs.c's clean_type_name() strips generics before storing
 * d->param_types — so Consumer<String> arrives as just "Consumer". This
 * is fine for graph-storage but loses the arg-type info the LSP needs
 * for SAM-binder substitution.
 *
 * patch_method_signatures_from_ast walks the file's AST, finds each
 * method/constructor declaration, builds its QN to match what's already
 * in the registry, then re-extracts the formal_parameter type texts
 * directly from the source (with generics preserved) and replaces the
 * registered func's signature with a template-aware version. */

static void patch_method_signatures_from_ast(JavaLSPContext *ctx, CBMTypeRegistry *reg,
                                             TSNode class_node, const char *enclosing_class_qn);

/* The next registered function of this QN after `row` (-1: the first), in
 * registration order. By name when the caller listed the functions in
 * ctx->func_names and none was added since; otherwise by a scan. */
static int java_func_row_next(JavaLSPContext *ctx, const CBMTypeRegistry *reg, const char *qn,
                              int row) {
    if (ctx->func_names && ctx->func_name_count == reg->func_count) {
        return row < 0 ? cbm_name_rows_first(&ctx->func_rows, ctx->func_rows_arena, ctx->func_names,
                                             ctx->func_name_count, qn)
                       : cbm_name_rows_next(&ctx->func_rows, ctx->func_names, ctx->func_name_count,
                                            qn, row);
    }
    for (int fi = row + 1; fi < reg->func_count; fi++) {
        CBM_LSP_WORK(1);
        if (reg->funcs[fi].qualified_name && strcmp(reg->funcs[fi].qualified_name, qn) == 0)
            return fi;
    }
    return -1;
}

static void patch_one_method(JavaLSPContext *ctx, CBMTypeRegistry *reg, TSNode method_node,
                             const char *class_qn, bool is_constructor) {
    TSNode name_node = ts_node_child_by_field_name(method_node, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *mname = java_node_text(ctx, name_node);
    if (!mname)
        return;
    char *method_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", class_qn, mname);

    /* Re-extract param types from the AST. */
    TSNode params = ts_node_child_by_field_name(method_node, "parameters", 10);
    if (ts_node_is_null(params))
        return;
    uint32_t pn = ts_node_named_child_count(params);
    const CBMType **ptypes = NULL;
    if (pn > 0) {
        ptypes = (const CBMType **)cbm_arena_alloc(ctx->arena, (size_t)(pn + 1) * sizeof(*ptypes));
        if (!ptypes)
            return;
    }
    int idx = 0;
    for (uint32_t i = 0; i < pn; i++) {
        TSNode p = ts_node_named_child(params, i);
        const char *pk = ts_node_type(p);
        if (strcmp(pk, "formal_parameter") != 0 && strcmp(pk, "spread_parameter") != 0) {
            continue;
        }
        TSNode ptype = ts_node_child_by_field_name(p, "type", 4);
        const CBMType *pt = cbm_type_unknown();
        if (!ts_node_is_null(ptype))
            pt = java_parse_type_node(ctx, ptype);
        if (strcmp(pk, "spread_parameter") == 0 && pt) {
            pt = cbm_type_slice(ctx->arena, pt);
        }
        ptypes[idx++] = pt;
    }
    if (ptypes)
        ptypes[idx] = NULL;

    /* Java overloads share a graph QN. Select the registry slot whose counted
     * signature has the same arity as this AST declaration; falling back to the
     * first QN match keeps the legacy no-signature path best-effort. */
    CBMRegisteredFunc *slot = NULL;
    CBMRegisteredFunc *first_qn_match = NULL;
    for (int fi = java_func_row_next(ctx, reg, method_qn, -1); fi >= 0;
         fi = java_func_row_next(ctx, reg, method_qn, fi)) {
        CBMRegisteredFunc *candidate = &reg->funcs[fi];
        if (!candidate->qualified_name || strcmp(candidate->qualified_name, method_qn) != 0)
            continue;
        if (!first_qn_match)
            first_qn_match = candidate;
        if (!candidate->signature || candidate->signature->kind != CBM_TYPE_FUNC)
            continue;
        int candidate_arity = 0;
        const CBMType *const *candidate_params = candidate->signature->data.func.param_types;
        if (candidate_params) {
            while (candidate_params[candidate_arity])
                candidate_arity++;
        }
        if (candidate_arity == idx) {
            slot = candidate;
            break;
        }
    }
    if (!slot)
        slot = first_qn_match;
    if (!slot)
        return;

    /* Re-extract return type from AST (only for methods, not constructors). */
    const CBMType **rtypes = NULL;
    if (!is_constructor) {
        TSNode rtype = ts_node_child_by_field_name(method_node, "type", 4);
        if (!ts_node_is_null(rtype)) {
            rtypes = (const CBMType **)cbm_arena_alloc(ctx->arena, 2 * sizeof(*rtypes));
            rtypes[0] = java_parse_type_node(ctx, rtype);
            rtypes[1] = NULL;
        }
    }
    if (is_constructor) {
        rtypes = (const CBMType **)cbm_arena_alloc(ctx->arena, 2 * sizeof(*rtypes));
        rtypes[0] = cbm_type_named(ctx->arena, class_qn);
        rtypes[1] = NULL;
    }

    /* Rebuild the FUNC type with both param-types and return-types. */
    slot->signature = cbm_type_func(ctx->arena, NULL, ptypes, rtypes);
}

static void patch_method_signatures_from_ast(JavaLSPContext *ctx, CBMTypeRegistry *reg,
                                             TSNode class_node, const char *enclosing_class_qn) {
    if (ts_node_is_null(class_node))
        return;
    const char *kind = ts_node_type(class_node);
    if (strcmp(kind, "class_declaration") != 0 && strcmp(kind, "interface_declaration") != 0 &&
        strcmp(kind, "enum_declaration") != 0 && strcmp(kind, "record_declaration") != 0) {
        return;
    }
    TSNode name_node = ts_node_child_by_field_name(class_node, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *cname = java_node_text(ctx, name_node);
    if (!cname)
        return;
    char *class_qn;
    if (enclosing_class_qn) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", enclosing_class_qn, cname);
    } else if (ctx->module_qn && ctx->module_qn[0]) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cname);
    } else {
        class_qn = cbm_arena_strdup(ctx->arena, cname);
    }

    TSNode body = java_type_declaration_body(class_node);
    if (ts_node_is_null(body))
        return;

    const char *saved = ctx->enclosing_class_qn;
    ctx->enclosing_class_qn = class_qn;
    push_enclosing_class(ctx, class_qn);

    uint32_t n = ts_node_named_child_count(body);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(body, i);
        const char *ck = ts_node_type(c);
        if (strcmp(ck, "method_declaration") == 0) {
            patch_one_method(ctx, reg, c, class_qn, false);
        } else if (strcmp(ck, "constructor_declaration") == 0) {
            patch_one_method(ctx, reg, c, class_qn, true);
        } else if (strcmp(ck, "class_declaration") == 0 ||
                   strcmp(ck, "interface_declaration") == 0 ||
                   strcmp(ck, "enum_declaration") == 0 || strcmp(ck, "record_declaration") == 0) {
            patch_method_signatures_from_ast(ctx, reg, c, class_qn);
        }
    }
    pop_enclosing_class(ctx);
    ctx->enclosing_class_qn = saved;
}

/* ── AST-driven field metadata population ─────────────────────────── */

/* Append (field_name, field_type) to the registry slot for `class_qn`.
 * Used by populate_class_fields_from_ast so eval_field_access can resolve
 * `obj.field.method()` for arbitrary receivers, not just `this`. */
static void append_field_to_class(CBMTypeRegistry *reg, CBMArena *a, const char *class_qn,
                                  const char *field_name, const CBMType *ftype) {
    CBMRegisteredType *slot = cbm_registry_first_own_type(reg, class_qn);
    if (!slot)
        return;

    int existing = 0;
    if (slot->field_names) {
        while (slot->field_names[existing])
            existing++;
    }
    const char **new_names =
        (const char **)cbm_arena_alloc(a, (size_t)(existing + 2) * sizeof(*new_names));
    const CBMType **new_types =
        (const CBMType **)cbm_arena_alloc(a, (size_t)(existing + 2) * sizeof(*new_types));
    if (!new_names || !new_types)
        return;
    for (int j = 0; j < existing; j++) {
        new_names[j] = slot->field_names[j];
        new_types[j] = slot->field_types[j];
    }
    new_names[existing] = cbm_arena_strdup(a, field_name);
    new_types[existing] = ftype ? ftype : cbm_type_unknown();
    new_names[existing + 1] = NULL;
    new_types[existing + 1] = NULL;
    slot->field_names = new_names;
    slot->field_types = new_types;
}

/* Walk a class_declaration / interface_declaration / enum_declaration body
 * and append each field_declaration to its containing class's registry
 * field arrays. Recurses into nested type declarations. */
static void populate_class_fields_from_ast(JavaLSPContext *ctx, CBMTypeRegistry *reg,
                                           TSNode class_node, const char *enclosing_class_qn) {
    if (ts_node_is_null(class_node))
        return;
    const char *kind = ts_node_type(class_node);
    if (strcmp(kind, "class_declaration") != 0 && strcmp(kind, "interface_declaration") != 0 &&
        strcmp(kind, "enum_declaration") != 0 && strcmp(kind, "record_declaration") != 0) {
        return;
    }
    TSNode name_node = ts_node_child_by_field_name(class_node, "name", 4);
    if (ts_node_is_null(name_node))
        return;
    char *cname = java_node_text(ctx, name_node);
    if (!cname)
        return;

    char *class_qn;
    if (enclosing_class_qn) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", enclosing_class_qn, cname);
    } else if (ctx->module_qn && ctx->module_qn[0]) {
        class_qn = cbm_arena_sprintf(ctx->arena, "%s.%s", ctx->module_qn, cname);
    } else {
        class_qn = cbm_arena_strdup(ctx->arena, cname);
    }

    TSNode body = java_type_declaration_body(class_node);
    if (ts_node_is_null(body))
        return;
    /* Snapshot enclosing-class stack so java_parse_type_node sees inner-class
     * scope when parsing field types like `Greeter` inside class `Main`. */
    const char *saved_enc = ctx->enclosing_class_qn;
    ctx->enclosing_class_qn = class_qn;
    push_enclosing_class(ctx, class_qn);

    uint32_t n = ts_node_named_child_count(body);
    for (uint32_t i = 0; i < n; i++) {
        TSNode c = ts_node_named_child(body, i);
        const char *ck = ts_node_type(c);
        if (strcmp(ck, "field_declaration") == 0) {
            TSNode tn = ts_node_child_by_field_name(c, "type", 4);
            const CBMType *ftype =
                ts_node_is_null(tn) ? cbm_type_unknown() : java_parse_type_node(ctx, tn);
            uint32_t fcc = ts_node_named_child_count(c);
            for (uint32_t j = 0; j < fcc; j++) {
                TSNode dec = ts_node_named_child(c, j);
                if (strcmp(ts_node_type(dec), "variable_declarator") != 0)
                    continue;
                TSNode dname = ts_node_child_by_field_name(dec, "name", 4);
                if (ts_node_is_null(dname))
                    continue;
                char *fname = java_node_text(ctx, dname);
                if (fname)
                    append_field_to_class(reg, ctx->arena, class_qn, fname, ftype);
            }
        } else if (strcmp(ck, "class_declaration") == 0 ||
                   strcmp(ck, "interface_declaration") == 0 ||
                   strcmp(ck, "enum_declaration") == 0 || strcmp(ck, "record_declaration") == 0) {
            populate_class_fields_from_ast(ctx, reg, c, class_qn);
        }
    }
    pop_enclosing_class(ctx);
    ctx->enclosing_class_qn = saved_enc;
}

/* ── Top-level entry: cbm_run_java_lsp ────────────────────────────── */

extern const TSLanguage *tree_sitter_java(void);

enum { JAVA_SCRATCH_ARENA_BLOCK = 4096 };

void cbm_run_java_lsp(CBMArena *arena, CBMFileResult *result, const char *source, int source_len,
                      TSNode root) {
    if (!arena || !result || !source)
        return;

    CBMTypeRegistry reg;
    cbm_registry_init(&reg, arena);

    /* Java stdlib — java.lang/util/io/etc. */
    cbm_java_stdlib_register(&reg, arena);

    /* Module QN comes from the file result. */
    const char *module_qn = result->module_qn ? result->module_qn : "";

    JavaLSPContext ctx;
    java_lsp_init(&ctx, arena, source, source_len, &reg, NULL, module_qn, &result->resolved_calls);

    /* Add imports collected by extract_imports.c — they are stored as
     * (local_name, module_path = full Java path). We translate to the LSP
     * import shape here.
     *
     * Note: extract_imports.c can't tell static / on-demand from the AST in
     * a uniform way, so the LSP re-scans the AST for those distinctions in
     * java_lsp_process_file. We still re-emit TYPE imports here so that
     * resolution works even if process_file's import scan misses
     * pre-grammar-version edge cases. */
    for (int i = 0; i < result->imports.count; i++) {
        CBMImport *imp = &result->imports.items[i];
        if (!imp->local_name || !imp->module_path)
            continue;
        java_lsp_add_import(&ctx, imp->local_name, imp->module_path, CBM_JAVA_IMPORT_TYPE);
    }

    /* Register file-local defs into the registry. Its lookups run while it
     * fills, so it indexes its types as they come, in a scratch arena. */
    CBMArena scratch;
    cbm_arena_init_lazy(&scratch, JAVA_SCRATCH_ARENA_BLOCK);
    reg.tail_arena = &scratch;
    register_local_func_or_type_from_file(&ctx, &reg, result);

    /* Overloads share a QN, so patching a method asks for all of its registrations. */
    ctx.func_rows_arena = &scratch;
    ctx.func_names =
        reg.func_count > 0
            ? (const char **)cbm_arena_alloc(&scratch, (size_t)reg.func_count * sizeof(char *))
            : NULL;
    ctx.func_name_count = ctx.func_names ? reg.func_count : 0;
    for (int fi = 0; fi < ctx.func_name_count; fi++)
        ctx.func_names[fi] = reg.funcs[fi].qualified_name;

    /* Populate field metadata from the AST so eval_field_access works on
     * receivers other than `this`. Also patch method signatures with
     * generics-preserving types (extract_defs strips generics from
     * d->param_types via clean_type_name). */
    uint32_t rn = ts_node_named_child_count(root);
    for (uint32_t i = 0; i < rn; i++) {
        TSNode c = ts_node_named_child(root, i);
        const char *ck = ts_node_type(c);
        if (strcmp(ck, "class_declaration") == 0 || strcmp(ck, "interface_declaration") == 0 ||
            strcmp(ck, "enum_declaration") == 0 || strcmp(ck, "record_declaration") == 0) {
            populate_class_fields_from_ast(&ctx, &reg, c, NULL);
            patch_method_signatures_from_ast(&ctx, &reg, c, NULL);
        }
    }
    ctx.func_names = NULL;
    ctx.func_name_count = 0;

    /* Walk the file. */
    java_lsp_process_file(&ctx, root);
    cbm_arena_destroy(&scratch);
}

/* ── Cross-file LSP ───────────────────────────────────────────────── */

void cbm_java_register_lsp_defs(CBMArena *arena, CBMTypeRegistry *reg, const CBMLSPDef *defs,
                                int def_count) {
    for (int i = 0; i < def_count; i++) {
        const CBMLSPDef *d = &defs[i];
        if (!d->qualified_name || !d->short_name || !d->label)
            continue;
        if (strcmp(d->label, "Class") == 0 || strcmp(d->label, "Interface") == 0 ||
            strcmp(d->label, "Enum") == 0 || strcmp(d->label, "Type") == 0) {
            CBMRegisteredType rt;
            memset(&rt, 0, sizeof(rt));
            rt.qualified_name = d->qualified_name;
            rt.short_name = d->short_name;
            rt.is_interface = (strcmp(d->label, "Interface") == 0) || d->is_interface;
            /* Project marker (java_is_project_type) and the package that
             * qualifies the type's own member signatures. */
            rt.namespace_qn = (d->namespace_name && d->namespace_name[0]) ? d->namespace_name
                              : (d->def_module_qn && d->def_module_qn[0]) ? d->def_module_qn
                                                                          : d->qualified_name;
            /* Embedded types from "|"-separated text. */
            if (d->embedded_types && d->embedded_types[0]) {
                int n = 1;
                for (const char *p = d->embedded_types; *p; p++)
                    if (*p == '|')
                        n++;
                const char **emb =
                    (const char **)cbm_arena_alloc(arena, (size_t)(n + 1) * sizeof(*emb));
                int idx = 0;
                const char *start = d->embedded_types;
                while (*start) {
                    const char *end = start;
                    while (*end && *end != '|')
                        end++;
                    if (end > start) {
                        emb[idx++] = cbm_arena_strndup(arena, start, (size_t)(end - start));
                    }
                    if (!*end)
                        break;
                    start = end + 1;
                }
                emb[idx] = NULL;
                rt.embedded_types = emb;
            }
            cbm_registry_add_type(reg, rt);
        } else if (strcmp(d->label, "Method") == 0 || strcmp(d->label, "Function") == 0 ||
                   strcmp(d->label, "Constructor") == 0) {
            CBMRegisteredFunc rf;
            memset(&rf, 0, sizeof(rf));
            rf.qualified_name = d->qualified_name;
            rf.short_name = d->short_name;
            rf.min_params = -1;
            rf.receiver_type = d->receiver_type;
            JavaSignatureParseContext parse_ctx = {
                .parent_class = d->receiver_type,
                .module_qn = d->def_module_qn,
                .registry = reg,
            };
            const CBMType **ptypes = cbm_type_materialize_signature_params(
                arena, d->signature_param_types, d->signature_param_count,
                java_signature_parse_type, &parse_ctx);
            /* Build single-return signature from return_types text. */
            const CBMType *ret = NULL;
            if (d->return_types && d->return_types[0]) {
                const char *no_pipe = d->return_types;
                const char *bar = strchr(no_pipe, '|');
                const char *first;
                if (bar) {
                    first = cbm_arena_strndup(arena, no_pipe, (size_t)(bar - no_pipe));
                } else {
                    first = no_pipe;
                }
                ret = parse_param_text(arena, first, d->def_module_qn);
            }
            const CBMType **rtypes = NULL;
            if (ret) {
                rtypes = (const CBMType **)cbm_arena_alloc(arena, 2 * sizeof(*rtypes));
                rtypes[0] = ret;
                rtypes[1] = NULL;
            }
            rf.signature = cbm_type_func(arena, NULL, ptypes, rtypes);
            cbm_registry_add_func(reg, rf);
        }
    }
}

/* ── Tier 2: shared cross-registry + per-file overlay (#1669) ──────────
 *
 * Without this, every Java file rebuilt a whole registry from its filtered def
 * set. That set is reduced by a constant FACTOR, not to a constant SIZE, so it
 * grew with the corpus (measured 1,292 -> 5,031 defs/file as the tree went
 * 179k -> 689k defs) and cross-file LSP became O(files x corpus_defs): 3.7
 * ms/file on v0.9.0 versus 208.9 ms/file on v0.10.5.
 *
 * Build the JVM def universe ONCE, seal it read-only, and share it across
 * workers. Kotlin defs are included deliberately: a mixed source root resolves
 * Java->Kotlin calls, and dropping them here would silently lose those edges. */
/* Declared in src/pipeline/pass_lsp_cross.h; extern'd here to keep the
 * internal/cbm layer free of src/pipeline includes. */
extern void cbm_pxc_count_perfile_defs(uint64_t defs);

CBMTypeRegistry *cbm_java_build_cross_registry(CBMArena *arena, CBMLSPDef *defs, int def_count) {
    if (!arena) {
        return NULL;
    }
    CBMTypeRegistry *reg = (CBMTypeRegistry *)cbm_arena_alloc(arena, sizeof(*reg));
    if (!reg) {
        return NULL;
    }
    cbm_registry_init(reg, arena);
    cbm_java_stdlib_register(reg, arena);
    /* Two-phase registration, same idiom as the per-file Pass 1a/1b split.
     *
     * Func registration parses signatures, and parse_param_text_full qualifies
     * bare type names via cbm_registry_lookup_type. Before finalize that lookup
     * is a LINEAR scan over every type registered so far, so one mixed pass is
     * O(defs x types) — measured 0.44 ms/def at 689k defs, i.e. a ~300 s
     * sequential build that erased the win of sharing the registry at all.
     *
     * Register all TYPES first (their registration does no lookups), finalize
     * once so the type-QN buckets exist, then register FUNCS with O(1) type
     * lookups, and finalize again to index the funcs. parse_param_text_full
     * takes the registry const — no stub types appear post-finalize, so the
     * post-finalize tail stays empty. Bonus over the old one-pass order: a
     * signature can now resolve a type that appears LATER in defs[], the same
     * source-order independence the per-file path already guarantees. */
    /* def_count == 0 is a valid corpus (no Java files): arena_alloc(0) returns
     * NULL, which must not be mistaken for OOM — the empty registry is still
     * built, finalized, and shared. */
    CBMLSPDef *jvm = NULL;
    if (def_count > 0) {
        jvm = (CBMLSPDef *)cbm_arena_alloc(arena, (size_t)def_count * sizeof(*jvm));
        if (!jvm) {
            return NULL;
        }
    }
    /* Stable two-pass partition: types in defs[] order, then funcs in defs[]
     * order. Func registration order is load-bearing — overload ties resolve
     * to the FIRST registered QN match — so no swap-based partition. */
    int total = 0;
    for (int i = 0; i < def_count; i++) {
        const char *lb = defs[i].label;
        if ((defs[i].lang == CBM_LANG_JAVA || defs[i].lang == CBM_LANG_KOTLIN) && lb &&
            (strcmp(lb, "Class") == 0 || strcmp(lb, "Interface") == 0 || strcmp(lb, "Enum") == 0 ||
             strcmp(lb, "Type") == 0)) {
            jvm[total++] = defs[i];
        }
    }
    int type_count = total;
    for (int i = 0; i < def_count; i++) {
        const char *lb = defs[i].label;
        if ((defs[i].lang == CBM_LANG_JAVA || defs[i].lang == CBM_LANG_KOTLIN) &&
            !(lb && (strcmp(lb, "Class") == 0 || strcmp(lb, "Interface") == 0 ||
                     strcmp(lb, "Enum") == 0 || strcmp(lb, "Type") == 0))) {
            jvm[total++] = defs[i];
        }
    }
    cbm_java_register_lsp_defs(arena, reg, jvm, type_count);
    cbm_registry_finalize(reg);
    if (total > type_count) { /* jvm is NULL for an empty corpus: no offset */
        cbm_java_register_lsp_defs(arena, reg, jvm + type_count, total - type_count);
    }
    cbm_registry_finalize(reg);
    /* java_receiver_is_external asks "does the project declare a type in
     * this package?" per unresolved receiver: a binary search on this order. */
    cbm_registry_build_type_qn_order(reg, arena);
    reg->read_only = true; /* seal: shared Tier-2 registry is read-only during resolve */
    return reg;
}

/* Per-file resolve against the shared base. The overlay holds exactly THIS
 * FILE's own definitions (from the extract result), because patch_one_method()
 * refines signatures from the AST and those writes must land on a private
 * copy: its types live in the per-file arena, and the shared base is sealed
 * read-only. Everything else — same-package siblings included — resolves
 * through overlay.fallback into the shared registry.
 *
 * Scope matters for complexity, not just safety: a MODULE- or NAMESPACE-scoped
 * overlay pays package-size per file, which is quadratic on repos that
 * concentrate files in large packages (the #1669 growth pattern; pinned by
 * test_complexity.c's shared-package gate). Own-file scope is O(file). */
void cbm_run_java_lsp_cross_with_registry(CBMArena *arena, CBMFileResult *result,
                                          const char *source, int source_len, const char *module_qn,
                                          CBMTypeRegistry *reg, const char **import_names,
                                          const char **import_qns, int import_count,
                                          TSTree *cached_tree, CBMResolvedCallArray *out) {
    if (!arena || !result || !source || !reg || !out) {
        return;
    }

    CBMTypeRegistry overlay;
    cbm_registry_init(&overlay, arena);
    overlay.fallback = reg;

    JavaLSPContext ctx;
    java_lsp_init(&ctx, arena, source, source_len, &overlay, NULL, module_qn, out);

    /* Index the overlay only — the base is already finalized. Scratch arena so
     * per-file bucket allocations do not accumulate in the pipeline-lifetime
     * arena across a large repo. Registration already finds its own types there. */
    CBMArena idx_arena;
    cbm_arena_init(&idx_arena);
    overlay.tail_arena = &idx_arena;
    register_local_func_or_type_from_file(&ctx, &overlay, result);
    cbm_pxc_count_perfile_defs((uint64_t)result->defs.count);
    cbm_registry_finalize_into(&overlay, &idx_arena);

    TSTree *tree = cached_tree;
    bool owns_tree = false;
    if (!tree) {
        TSParser *parser = ts_parser_new();
        if (!parser) {
            cbm_arena_destroy(&idx_arena);
            return;
        }
        ts_parser_set_language(parser, tree_sitter_java());
        tree = cbm_parse_source(parser, source, (uint32_t)source_len, (TSParseOptions){0});
        ts_parser_delete(parser);
        owns_tree = true;
    }
    if (!tree) {
        cbm_arena_destroy(&idx_arena);
        return;
    }
    TSNode root = ts_tree_root_node(tree);

    for (int i = 0; i < import_count; i++) {
        if (!import_names[i] || !import_qns[i]) {
            continue;
        }
        java_lsp_add_import(&ctx, import_names[i], import_qns[i], CBM_JAVA_IMPORT_TYPE);
    }

    java_lsp_process_file(&ctx, root);
    cbm_arena_destroy(&idx_arena);

    if (owns_tree) {
        ts_tree_delete(tree);
    }
}

/* The per-file fallback when no shared cross registry was built. Its
 * registry has no fallback layer, so java_receiver_is_external never fires
 * here: library calls keep the textual registry fallback, as before. */
void cbm_run_java_lsp_cross(CBMArena *arena, const char *source, int source_len,
                            const char *module_qn, CBMLSPDef *defs, int def_count,
                            const char **import_names, const char **import_qns, int import_count,
                            TSTree *cached_tree, CBMResolvedCallArray *out) {
    if (!arena || !source)
        return;

    CBMTypeRegistry reg;
    cbm_registry_init(&reg, arena);
    cbm_java_stdlib_register(&reg, arena);

    /* Register cross-file defs. */
    cbm_java_register_lsp_defs(arena, &reg, defs, def_count);

    /* Build the hash indexes: without this every lookup_type/func/method in
     * the walk below is a LINEAR scan over the whole cross registry —
     * O(lookups x defs) per file. Index allocations go to a per-call scratch
     * arena: reg's arena is the pipeline-lifetime result arena, and per-file
     * bucket allocations there accumulate GBs across a large repo. */
    CBMArena idx_arena;
    cbm_arena_init(&idx_arena);
    cbm_registry_finalize_into(&reg, &idx_arena);

    /* Parse if needed. */
    TSTree *tree = cached_tree;
    bool owns_tree = false;
    if (!tree) {
        TSParser *parser = ts_parser_new();
        ts_parser_set_language(parser, tree_sitter_java());
        tree = cbm_parse_source(parser, source, (uint32_t)source_len, (TSParseOptions){0});
        ts_parser_delete(parser);
        owns_tree = true;
    }
    if (!tree) {
        cbm_arena_destroy(&idx_arena);
        return;
    }
    TSNode root = ts_tree_root_node(tree);

    JavaLSPContext ctx;
    java_lsp_init(&ctx, arena, source, source_len, &reg, NULL, module_qn, out);

    /* Apply caller-supplied imports. */
    for (int i = 0; i < import_count; i++) {
        if (!import_names[i] || !import_qns[i])
            continue;
        java_lsp_add_import(&ctx, import_names[i], import_qns[i], CBM_JAVA_IMPORT_TYPE);
    }

    java_lsp_process_file(&ctx, root);
    cbm_arena_destroy(&idx_arena);

    if (owns_tree)
        ts_tree_delete(tree);
}

void cbm_batch_java_lsp_cross(CBMArena *arena, CBMBatchJavaLSPFile *files, int file_count,
                              CBMResolvedCallArray *out) {
    if (!files || file_count <= 0)
        return;
    for (int i = 0; i < file_count; i++) {
        cbm_run_java_lsp_cross(arena, files[i].source, files[i].source_len, files[i].module_qn,
                               files[i].defs, files[i].def_count, files[i].import_names,
                               files[i].import_qns, files[i].import_count, files[i].cached_tree,
                               &out[i]);
    }
}
