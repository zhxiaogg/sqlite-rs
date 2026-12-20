/*
 * Real C conformance test for libvsqlite_capi via vsqlite3.h.
 *
 * Exercises:
 *   - sqlite3_open / sqlite3_open_v2 / sqlite3_close / sqlite3_close_v2
 *   - sqlite3_exec (DDL, DML, SELECT callback, error + sqlite3_free)
 *   - sqlite3_prepare_v2 (with pzTail) / sqlite3_bind_* / sqlite3_step /
 *     sqlite3_reset / sqlite3_clear_bindings / sqlite3_finalize
 *   - sqlite3_column_* (count, name, type, int, int64, double, text, blob, bytes)
 *   - sqlite3_changes / sqlite3_total_changes / sqlite3_last_insert_rowid
 *   - sqlite3_errcode / sqlite3_extended_errcode / sqlite3_errmsg
 *   - NULL-pointer and negative-length defensive checks
 */

#include "vsqlite3.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond)                                                          \
    do {                                                                     \
        if (!(cond)) {                                                       \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);  \
            return 1;                                                        \
        }                                                                    \
    } while (0)

typedef struct {
    int rows;
    int64_t sum_id;
} ExecCtx;

static int exec_row_cb(void *arg, int n_cols, char **vals, char **cols) {
    ExecCtx *ctx = (ExecCtx *)arg;
    if (n_cols != 2 || cols == NULL || vals == NULL) {
        return 1;
    }
    if (strcmp(cols[0], "id") != 0 || strcmp(cols[1], "name") != 0) {
        return 1;
    }
    if (vals[0] != NULL) {
        ctx->sum_id += atoll(vals[0]);
    }
    ctx->rows += 1;
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s <db_path>\n", argv[0]);
        return 2;
    }
    const char *db_path = argv[1];

    /* 1. Defensive NULL-pointer & misuse checks */
    CHECK(sqlite3_open(NULL, NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_close(NULL) == SQLITE_OK);
    CHECK(sqlite3_close_v2(NULL) == SQLITE_OK);
    CHECK(sqlite3_errcode(NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_extended_errcode(NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_errmsg(NULL) != NULL);
    CHECK(sqlite3_changes(NULL) == 0);
    CHECK(sqlite3_total_changes(NULL) == 0);
    CHECK(sqlite3_last_insert_rowid(NULL) == 0);
    CHECK(sqlite3_exec(NULL, "SELECT 1", NULL, NULL, NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_prepare_v2(NULL, "SELECT 1", -1, NULL, NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_step(NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_reset(NULL) == SQLITE_OK);
    CHECK(sqlite3_finalize(NULL) == SQLITE_OK);
    CHECK(sqlite3_clear_bindings(NULL) == SQLITE_MISUSE);
    CHECK(sqlite3_column_count(NULL) == 0);
    CHECK(sqlite3_column_name(NULL, 0) == NULL);
    CHECK(sqlite3_column_type(NULL, 0) == SQLITE_NULL);
    sqlite3_free(NULL);

    /* 2. Open file-backed database */
    sqlite3 *db = NULL;
    CHECK(sqlite3_open(db_path, &db) == SQLITE_OK);
    CHECK(db != NULL);
    CHECK(sqlite3_errcode(db) == SQLITE_OK);

    /* 3. Create schema via sqlite3_exec */
    char *errmsg = NULL;
    const char *ddl =
        "CREATE TABLE users ("
        "  id INTEGER PRIMARY KEY,"
        "  name TEXT NOT NULL,"
        "  balance REAL,"
        "  avatar BLOB,"
        "  bio TEXT"
        ");";
    CHECK(sqlite3_exec(db, ddl, NULL, NULL, &errmsg) == SQLITE_OK);
    CHECK(errmsg == NULL);

    /* 4. Prepared statement INSERT with all bind types & pzTail */
    const char *ins_sql =
        "INSERT INTO users (id, name, balance, avatar, bio) VALUES (?, ?, ?, ?, ?); -- tail";
    sqlite3_stmt *ins = NULL;
    const char *tail = NULL;
    CHECK(sqlite3_prepare_v2(db, ins_sql, -1, &ins, &tail) == SQLITE_OK);
    CHECK(ins != NULL);
    CHECK(tail != NULL && strcmp(tail, " -- tail") == 0);

    /* Negative blob length & out-of-range bind index must return error cleanly */
    const unsigned char raw_blob[4] = {0xCA, 0xFE, 0xBA, 0xBE};
    CHECK(sqlite3_bind_blob(ins, 4, raw_blob, -1, SQLITE_TRANSIENT) == SQLITE_MISUSE);
    CHECK(sqlite3_bind_int(ins, 0, 1) == SQLITE_RANGE);
    CHECK(sqlite3_bind_int(ins, 6, 1) == SQLITE_RANGE);

    /* Insert row 1 (Alice) using SQLITE_TRANSIENT buffer mutated immediately */
    char name_buf[16];
    strcpy(name_buf, "Alice");
    CHECK(sqlite3_bind_int64(ins, 1, 100) == SQLITE_OK);
    CHECK(sqlite3_bind_text(ins, 2, name_buf, -1, SQLITE_TRANSIENT) == SQLITE_OK);
    strcpy(name_buf, "MUTATED");
    CHECK(sqlite3_bind_double(ins, 3, 125.75) == SQLITE_OK);
    CHECK(sqlite3_bind_blob(ins, 4, raw_blob, 4, SQLITE_TRANSIENT) == SQLITE_OK);
    CHECK(sqlite3_bind_null(ins, 5) == SQLITE_OK);

    CHECK(sqlite3_step(ins) == SQLITE_DONE);
    CHECK(sqlite3_changes(db) == 1);
    CHECK(sqlite3_total_changes(db) == 1);
    CHECK(sqlite3_last_insert_rowid(db) == 100);

    /* Reset, clear bindings, insert row 2 (Bob) */
    CHECK(sqlite3_reset(ins) == SQLITE_OK);
    CHECK(sqlite3_clear_bindings(ins) == SQLITE_OK);
    CHECK(sqlite3_bind_int(ins, 1, 200) == SQLITE_OK);
    CHECK(sqlite3_bind_text(ins, 2, "Bob", 3, SQLITE_STATIC) == SQLITE_OK);
    CHECK(sqlite3_bind_double(ins, 3, -42.5) == SQLITE_OK);
    CHECK(sqlite3_bind_null(ins, 4) == SQLITE_OK);
    CHECK(sqlite3_bind_text(ins, 5, "verified C-ABI", -1, SQLITE_STATIC) == SQLITE_OK);

    CHECK(sqlite3_step(ins) == SQLITE_DONE);
    CHECK(sqlite3_changes(db) == 1);
    CHECK(sqlite3_total_changes(db) == 2);
    CHECK(sqlite3_last_insert_rowid(db) == 200);

    /* Closing with an unfinalized statement must return SQLITE_BUSY */
    CHECK(sqlite3_close(db) == SQLITE_BUSY);
    CHECK(sqlite3_finalize(ins) == SQLITE_OK);

    /* 5. Query rows via prepared statement and verify all column accessors */
    sqlite3_stmt *sel = NULL;
    CHECK(sqlite3_prepare_v2(
              db,
              "SELECT id, name, balance, avatar, bio FROM users WHERE id >= ? ORDER BY id",
              -1,
              &sel,
              NULL) == SQLITE_OK);
    CHECK(sel != NULL);
    CHECK(sqlite3_column_count(sel) == 5);
    CHECK(strcmp(sqlite3_column_name(sel, 0), "id") == 0);
    CHECK(strcmp(sqlite3_column_name(sel, 1), "name") == 0);
    CHECK(strcmp(sqlite3_column_name(sel, 2), "balance") == 0);
    CHECK(strcmp(sqlite3_column_name(sel, 3), "avatar") == 0);
    CHECK(strcmp(sqlite3_column_name(sel, 4), "bio") == 0);
    CHECK(sqlite3_column_name(sel, 5) == NULL);

    CHECK(sqlite3_bind_int(sel, 1, 100) == SQLITE_OK);

    /* Row 1: Alice */
    CHECK(sqlite3_step(sel) == SQLITE_ROW);
    CHECK(sqlite3_column_type(sel, 0) == SQLITE_INTEGER);
    CHECK(sqlite3_column_int(sel, 0) == 100);
    CHECK(sqlite3_column_int64(sel, 0) == 100);
    CHECK(sqlite3_column_type(sel, 1) == SQLITE_TEXT);
    const unsigned char *alice_name = sqlite3_column_text(sel, 1);
    CHECK(alice_name != NULL && strcmp((const char *)alice_name, "Alice") == 0);
    CHECK(sqlite3_column_bytes(sel, 1) == 5);
    CHECK(sqlite3_column_type(sel, 2) == SQLITE_FLOAT);
    CHECK(fabs(sqlite3_column_double(sel, 2) - 125.75) < 1e-9);
    CHECK(sqlite3_column_type(sel, 3) == SQLITE_BLOB);
    CHECK(sqlite3_column_bytes(sel, 3) == 4);
    const void *got_blob = sqlite3_column_blob(sel, 3);
    CHECK(got_blob != NULL && memcmp(got_blob, raw_blob, 4) == 0);
    CHECK(sqlite3_column_type(sel, 4) == SQLITE_NULL);
    CHECK(sqlite3_column_text(sel, 4) == NULL);
    CHECK(sqlite3_column_bytes(sel, 4) == 0);

    /* Row 2: Bob */
    CHECK(sqlite3_step(sel) == SQLITE_ROW);
    CHECK(sqlite3_column_int64(sel, 0) == 200);
    const unsigned char *bob_name = sqlite3_column_text(sel, 1);
    const unsigned char *bob_bio = sqlite3_column_text(sel, 4);
    CHECK(bob_name != NULL && strcmp((const char *)bob_name, "Bob") == 0);
    CHECK(bob_bio != NULL && strcmp((const char *)bob_bio, "verified C-ABI") == 0);
    CHECK(fabs(sqlite3_column_double(sel, 2) - (-42.5)) < 1e-9);
    CHECK(sqlite3_column_type(sel, 3) == SQLITE_NULL);

    CHECK(sqlite3_step(sel) == SQLITE_DONE);
    CHECK(sqlite3_finalize(sel) == SQLITE_OK);

    /* 6. sqlite3_exec with callback */
    ExecCtx ctx = {0, 0};
    CHECK(sqlite3_exec(db, "SELECT id, name FROM users ORDER BY id;", exec_row_cb, &ctx, &errmsg) ==
          SQLITE_OK);
    CHECK(errmsg == NULL);
    CHECK(ctx.rows == 2);
    CHECK(ctx.sum_id == 300);

    /* 7. Error handling: duplicate primary key -> SQLITE_CONSTRAINT + sqlite3_free */
    int dup_rc = sqlite3_exec(
        db,
        "INSERT INTO users (id, name) VALUES (100, 'Duplicate');",
        NULL,
        NULL,
        &errmsg);
    CHECK(dup_rc == SQLITE_CONSTRAINT);
    CHECK(sqlite3_errcode(db) == SQLITE_CONSTRAINT);
    CHECK(sqlite3_extended_errcode(db) == SQLITE_CONSTRAINT);
    CHECK(sqlite3_errmsg(db) != NULL && strlen(sqlite3_errmsg(db)) > 0);
    CHECK(errmsg != NULL && strlen(errmsg) > 0);
    sqlite3_free(errmsg);
    errmsg = NULL;

    /* 8. Close cleanly (checkpoints WAL into main .db file) */
    CHECK(sqlite3_close(db) == SQLITE_OK);

    /* 9. Re-open readonly via sqlite3_open_v2 and verify write is rejected */
    sqlite3 *ro_db = NULL;
    CHECK(sqlite3_open_v2(db_path, &ro_db, SQLITE_OPEN_READONLY, NULL) == SQLITE_OK);
    CHECK(ro_db != NULL);
    int ro_rc = sqlite3_exec(
        ro_db,
        "INSERT INTO users (id, name) VALUES (300, 'ShouldFail');",
        NULL,
        NULL,
        &errmsg);
    CHECK(ro_rc == SQLITE_READONLY);
    CHECK(errmsg != NULL);
    sqlite3_free(errmsg);
    CHECK(sqlite3_close(ro_db) == SQLITE_OK);

    printf("c_api_test: ALL CHECKS PASSED\n");
    return 0;
}
