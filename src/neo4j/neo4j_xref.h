/*
 * neo4j_xref.h — Who, in any project, uses a Java type, method or constant by its
 * full name (pass_external_refs.c records those names; the match is made here).
 */
#ifndef CBM_NEO4J_XREF_H
#define CBM_NEO4J_XREF_H

#include "cypher/cypher.h"

#include <stdbool.h>
#include <stddef.h>

/* True for a full Java name: `com.acme.Type`, `com.acme.Type.member`. Only
 * letters, digits, '_', '$' and '.', so it can stand in a query as it is. */
bool cbm_neo4j_xref_is_full_name(const char *name);

/* Rows of every result, by project, file and line: project, qualified_name,
 * file_path, start_line, via.
 * via is the full name the row was found by. It differs from the name asked
 * for when the use goes through a subtype. */
typedef struct {
    cbm_cypher_result_t callers;   /* calls the method; for a type, creates it or
                                    * calls any member of it */
    cbm_cypher_result_t uses;      /* reads the constant or field; for a type, names
                                    * it without a call, or reads a member of it */
    cbm_cypher_result_t overrides; /* declares the method again, in a subtype at any
                                    * depth; via is its own full name */
    cbm_cypher_result_t subtypes;  /* extends / implements the type, at any depth */
    bool partial;                  /* a limit was reached: there may be more */
} cbm_neo4j_xref_t;

/* The uses of names[] in every project of the Neo4j that backs db_path. One on a
 * subtype that inherits the member counts; one on a subtype that declares its own
 * does not. A member at the end of a chain (`a.getB().getC()`) is found by
 * member, not by type. Returns 0, or -1 with err. Free with
 * cbm_neo4j_xref_free. */
int cbm_neo4j_xref_uses(const char *db_path, const char *project, const char *const *names,
                        int count, cbm_neo4j_xref_t *out, char *err, size_t err_sz);
void cbm_neo4j_xref_free(cbm_neo4j_xref_t *x);

/* The definitions of names[] in every project, in the same columns. A name may
 * be a chain as `ext_chains` keeps it: the member it ends in is meant. */
int cbm_neo4j_xref_definitions(const char *db_path, const char *project, const char *const *names,
                               int count, cbm_cypher_result_t *out, char *err, size_t err_sz);

#endif /* CBM_NEO4J_XREF_H */
