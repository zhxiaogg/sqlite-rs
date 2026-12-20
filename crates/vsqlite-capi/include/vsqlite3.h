/*
 * vsqlite3.h — C-ABI drop-in header for libvsqlite_capi (SQLite3 compatible subset).
 *
 * All functions are panic-safe (`catch_unwind`), validate NULL pointers and
 * negative lengths cleanly, and adhere to SQLite3 lifetime rules for returned
 * strings and buffers.
 */

#ifndef VSQLITE3_H
#define VSQLITE3_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* --------------------------------------------------------------------------
 * Opaque handles & fundamental types
 * -------------------------------------------------------------------------- */
typedef struct sqlite3 sqlite3;
typedef struct sqlite3_stmt sqlite3_stmt;

typedef int64_t sqlite3_int64;
typedef uint64_t sqlite3_uint64;

typedef void (*sqlite3_destructor_type)(void *);
typedef int (*sqlite3_callback)(void *, int, char **, char **);

/* Special destructor sentinels for sqlite3_bind_text / sqlite3_bind_blob */
#define SQLITE_STATIC    ((sqlite3_destructor_type)0)
#define SQLITE_TRANSIENT ((sqlite3_destructor_type)-1)

/* --------------------------------------------------------------------------
 * Result codes
 * -------------------------------------------------------------------------- */
#define SQLITE_OK          0
#define SQLITE_ERROR       1
#define SQLITE_INTERNAL    2
#define SQLITE_PERM        3
#define SQLITE_ABORT       4
#define SQLITE_BUSY        5
#define SQLITE_LOCKED      6
#define SQLITE_NOMEM       7
#define SQLITE_READONLY    8
#define SQLITE_INTERRUPT   9
#define SQLITE_IOERR      10
#define SQLITE_CORRUPT    11
#define SQLITE_NOTFOUND   12
#define SQLITE_FULL       13
#define SQLITE_CANTOPEN   14
#define SQLITE_PROTOCOL   15
#define SQLITE_EMPTY      16
#define SQLITE_SCHEMA     17
#define SQLITE_TOOBIG     18
#define SQLITE_CONSTRAINT 19
#define SQLITE_MISMATCH   20
#define SQLITE_MISUSE     21
#define SQLITE_NOLFS      22
#define SQLITE_AUTH       23
#define SQLITE_FORMAT     24
#define SQLITE_RANGE      25
#define SQLITE_NOTADB     26
#define SQLITE_ROW       100
#define SQLITE_DONE      101

/* --------------------------------------------------------------------------
 * Open flags (sqlite3_open_v2)
 * -------------------------------------------------------------------------- */
#define SQLITE_OPEN_READONLY   0x00000001
#define SQLITE_OPEN_READWRITE  0x00000002
#define SQLITE_OPEN_CREATE     0x00000004
#define SQLITE_OPEN_MEMORY     0x00000080
#define SQLITE_OPEN_NOMUTEX    0x00008000
#define SQLITE_OPEN_FULLMUTEX  0x00010000

/* --------------------------------------------------------------------------
 * Fundamental column datatypes (sqlite3_column_type)
 * -------------------------------------------------------------------------- */
#define SQLITE_INTEGER  1
#define SQLITE_FLOAT    2
#define SQLITE_TEXT     3
#define SQLITE_BLOB     4
#define SQLITE_NULL     5

/* --------------------------------------------------------------------------
 * Connection API
 * -------------------------------------------------------------------------- */
int sqlite3_open(const char *filename, sqlite3 **ppDb);
int sqlite3_open_v2(const char *filename, sqlite3 **ppDb, int flags, const char *zVfs);
int sqlite3_close(sqlite3 *db);
int sqlite3_close_v2(sqlite3 *db);

int sqlite3_errcode(sqlite3 *db);
int sqlite3_extended_errcode(sqlite3 *db);
const char *sqlite3_errmsg(sqlite3 *db);

int sqlite3_changes(sqlite3 *db);
int sqlite3_total_changes(sqlite3 *db);
sqlite3_int64 sqlite3_last_insert_rowid(sqlite3 *db);

int sqlite3_exec(
    sqlite3 *db,
    const char *sql,
    sqlite3_callback callback,
    void *arg,
    char **errmsg
);
void sqlite3_free(void *ptr);

/* --------------------------------------------------------------------------
 * Prepared Statement API
 * -------------------------------------------------------------------------- */
int sqlite3_prepare_v2(
    sqlite3 *db,
    const char *zSql,
    int nByte,
    sqlite3_stmt **ppStmt,
    const char **pzTail
);
int sqlite3_step(sqlite3_stmt *pStmt);
int sqlite3_reset(sqlite3_stmt *pStmt);
int sqlite3_finalize(sqlite3_stmt *pStmt);
int sqlite3_clear_bindings(sqlite3_stmt *pStmt);

/* Parameter binding (1-based index) */
int sqlite3_bind_null(sqlite3_stmt *pStmt, int idx);
int sqlite3_bind_int(sqlite3_stmt *pStmt, int idx, int val);
int sqlite3_bind_int64(sqlite3_stmt *pStmt, int idx, sqlite3_int64 val);
int sqlite3_bind_double(sqlite3_stmt *pStmt, int idx, double val);
int sqlite3_bind_text(
    sqlite3_stmt *pStmt,
    int idx,
    const char *val,
    int nByte,
    sqlite3_destructor_type destructor
);
int sqlite3_bind_blob(
    sqlite3_stmt *pStmt,
    int idx,
    const void *val,
    int nByte,
    sqlite3_destructor_type destructor
);

/* Result column inspection (0-based index) */
int sqlite3_column_count(sqlite3_stmt *pStmt);
const char *sqlite3_column_name(sqlite3_stmt *pStmt, int iCol);
int sqlite3_column_type(sqlite3_stmt *pStmt, int iCol);
int sqlite3_column_int(sqlite3_stmt *pStmt, int iCol);
sqlite3_int64 sqlite3_column_int64(sqlite3_stmt *pStmt, int iCol);
double sqlite3_column_double(sqlite3_stmt *pStmt, int iCol);
const unsigned char *sqlite3_column_text(sqlite3_stmt *pStmt, int iCol);
const void *sqlite3_column_blob(sqlite3_stmt *pStmt, int iCol);
int sqlite3_column_bytes(sqlite3_stmt *pStmt, int iCol);

#ifdef __cplusplus
}
#endif

#endif /* VSQLITE3_H */
