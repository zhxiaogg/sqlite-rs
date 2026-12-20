//! `vsqlite-capi` — Thin, audited `libsqlite3` C-ABI drop-in FFI shim over `vsqlite-sql`.
//!
//! # Safety Boundary
//! This crate intentionally lives **outside** `vsqlite-core` and `vsqlite-sql` (both of
//! which enforce `#![forbid(unsafe_code)]`). Every `extern "C"` entrypoint:
//! 1. Wraps Rust execution in [`std::panic::catch_unwind`] so panics never unwind across FFI.
//! 2. Validates NULL pointers, negative lengths, and out-of-range indices through pure-Rust
//!    guards in [`guards`] (verified by Kani bounded model checking) before any pointer access.
//! 3. Caches NUL-terminated buffers on the `sqlite3` / `sqlite3_stmt` structs so returned
//!    pointers obey SQLite3 lifetime guarantees without leaking or dangling (verified by Miri).

#![allow(non_camel_case_types)]

pub mod guards;
#[cfg(kani)]
mod kani_proofs;

use std::ffi::{c_char, c_double, c_int, c_uchar, c_void, CStr, CString};
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::ptr;

use vsqlite_sql::binder::{bind_statement, BoundStatement};
use vsqlite_sql::{
    parse_sql, Catalog, Connection, ExecResult, Row, SharedSimDisk, SqlError, Value,
};
use vsqlite_vfs::PosixFile;

use crate::guards::{
    bind_index_to_zero_based, bounded_cstr_prefix_len, col_index_guard, copy_transient_bytes,
    cstr_byte_len_guard, i64_to_c_int_saturating, nul_terminated_bytes, slice_len_guard,
    sql_first_statement_end, usize_to_c_int_saturating, validate_open_flags, CStrLenSpec,
};

// ---------------------------------------------------------------------------
// SQLite3 C-ABI constants
// ---------------------------------------------------------------------------

pub const SQLITE_OK: c_int = 0;
pub const SQLITE_ERROR: c_int = 1;
pub const SQLITE_INTERNAL: c_int = 2;
pub const SQLITE_PERM: c_int = 3;
pub const SQLITE_ABORT: c_int = 4;
pub const SQLITE_BUSY: c_int = 5;
pub const SQLITE_LOCKED: c_int = 6;
pub const SQLITE_NOMEM: c_int = 7;
pub const SQLITE_READONLY: c_int = 8;
pub const SQLITE_INTERRUPT: c_int = 9;
pub const SQLITE_IOERR: c_int = 10;
pub const SQLITE_CORRUPT: c_int = 11;
pub const SQLITE_NOTFOUND: c_int = 12;
pub const SQLITE_FULL: c_int = 13;
pub const SQLITE_CANTOPEN: c_int = 14;
pub const SQLITE_PROTOCOL: c_int = 15;
pub const SQLITE_EMPTY: c_int = 16;
pub const SQLITE_SCHEMA: c_int = 17;
pub const SQLITE_TOOBIG: c_int = 18;
pub const SQLITE_CONSTRAINT: c_int = 19;
pub const SQLITE_MISMATCH: c_int = 20;
pub const SQLITE_MISUSE: c_int = 21;
pub const SQLITE_NOLFS: c_int = 22;
pub const SQLITE_AUTH: c_int = 23;
pub const SQLITE_FORMAT: c_int = 24;
pub const SQLITE_RANGE: c_int = 25;
pub const SQLITE_NOTADB: c_int = 26;
pub const SQLITE_ROW: c_int = 100;
pub const SQLITE_DONE: c_int = 101;

// Open flags
pub const SQLITE_OPEN_READONLY: c_int = guards::FLAG_OPEN_READONLY;
pub const SQLITE_OPEN_READWRITE: c_int = guards::FLAG_OPEN_READWRITE;
pub const SQLITE_OPEN_CREATE: c_int = guards::FLAG_OPEN_CREATE;
pub const SQLITE_OPEN_MEMORY: c_int = guards::FLAG_OPEN_MEMORY;
pub const SQLITE_OPEN_NOMUTEX: c_int = 0x0000_8000;
pub const SQLITE_OPEN_FULLMUTEX: c_int = 0x0001_0000;

// Fundamental column datatypes
pub const SQLITE_INTEGER: c_int = 1;
pub const SQLITE_FLOAT: c_int = 2;
pub const SQLITE_TEXT: c_int = 3;
pub const SQLITE_BLOB: c_int = 4;
pub const SQLITE_NULL: c_int = 5;

/// C-ABI `sqlite3_int64`.
pub type sqlite3_int64 = i64;

/// C-ABI `sqlite3_destructor_type` represented as a raw pointer so sentinel values
/// [`SQLITE_STATIC`] (`0`) and [`SQLITE_TRANSIENT`] (`-1`) are valid without UB.
pub type sqlite3_destructor_type = *const c_void;

/// Sentinel telling SQLite that the caller guarantees the buffer outlives the statement.
/// (`vsqlite-capi` conservatively copies buffers for memory safety.)
pub const SQLITE_STATIC: sqlite3_destructor_type = ptr::null();

/// Sentinel telling SQLite to make an immediate private copy of the buffer.
pub const SQLITE_TRANSIENT: sqlite3_destructor_type = usize::MAX as *const c_void;

/// C-ABI callback signature for [`sqlite3_exec`].
pub type sqlite3_callback = Option<
    unsafe extern "C" fn(
        *mut c_void,
        c_int,
        *mut *mut c_char,
        *mut *mut c_char,
    ) -> c_int,
>;

static NULL_DB_ERRMSG: &[u8] = b"bad parameter or other API misuse\0";
static INTERNAL_PANIC_ERRMSG: &[u8] = b"internal error\0";

// ---------------------------------------------------------------------------
// Internal connection & statement representations
// ---------------------------------------------------------------------------

enum ConnBackend {
    File(Connection<PosixFile>),
    Memory(Connection<SharedSimDisk>),
}

impl ConnBackend {
    fn catalog(&self) -> &Catalog {
        match self {
            ConnBackend::File(c) => c.catalog(),
            ConnBackend::Memory(c) => c.catalog(),
        }
    }

    fn execute_params(&mut self, sql: &str, params: &[Value]) -> Result<ExecResult, SqlError> {
        match self {
            ConnBackend::File(c) => c.execute_params(sql, params),
            ConnBackend::Memory(c) => c.execute_params(sql, params),
        }
    }
}

/// Opaque SQLite3 database connection handle (`typedef struct sqlite3 sqlite3;`).
pub struct sqlite3 {
    backend: ConnBackend,
    readonly: bool,
    last_errcode: c_int,
    last_errmsg: CString,
    last_changes: i64,
    total_changes: i64,
    last_insert_rowid: i64,
    active_stmts: usize,
    zombie: bool,
}

impl sqlite3 {
    fn new(backend: ConnBackend, readonly: bool) -> Self {
        Self {
            backend,
            readonly,
            last_errcode: SQLITE_OK,
            last_errmsg: make_cstring("not an error"),
            last_changes: 0,
            total_changes: 0,
            last_insert_rowid: 0,
            active_stmts: 0,
            zombie: false,
        }
    }

    fn set_ok(&mut self) {
        self.last_errcode = SQLITE_OK;
        self.last_errmsg = make_cstring("not an error");
    }

    fn set_error(&mut self, code: c_int, msg: &str) -> c_int {
        self.last_errcode = code;
        self.last_errmsg = make_cstring(msg);
        code
    }

    fn record_modify(&mut self, rows_affected: u64, last_insert_rowid: Option<i64>) {
        let delta = i64::try_from(rows_affected).unwrap_or(i64::MAX);
        self.last_changes = delta;
        self.total_changes = self.total_changes.saturating_add(delta);
        if let Some(rowid) = last_insert_rowid {
            self.last_insert_rowid = rowid;
        }
    }
}

/// Opaque SQLite3 prepared statement handle (`typedef struct sqlite3_stmt sqlite3_stmt;`).
pub struct sqlite3_stmt {
    db: *mut sqlite3,
    sql: String,
    is_write: bool,
    params: Vec<Value>,
    columns: Vec<CString>,
    rows: Vec<Row>,
    row_index: Option<usize>,
    executed: bool,
    done: bool,
    last_rc: c_int,
    /// Per-column cached NUL-terminated text/blob buffers for the current row.
    /// Pre-sized to the current row's column count on each `SQLITE_ROW` so
    /// accessing column `j` never reallocates the outer `Vec` or invalidates
    /// pointers previously returned for column `i != j`.
    col_text_cache: Vec<Option<Box<[u8]>>>,
}

impl sqlite3_stmt {
    fn current_row(&self) -> Option<&Row> {
        let idx = self.row_index?;
        self.rows.get(idx)
    }

    fn current_value(&self, i_col: c_int) -> Option<&Value> {
        let row = self.current_row()?;
        let idx = col_index_guard(i_col, row.len())?;
        row.get(idx)
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn ffi_guard_rc<F: FnOnce() -> c_int>(f: F) -> c_int {
    match std::panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(rc) => rc,
        Err(_) => SQLITE_INTERNAL,
    }
}

fn ffi_guard_or<T, F: FnOnce() -> T>(default: T, f: F) -> T {
    match std::panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(v) => v,
        Err(_) => default,
    }
}

fn make_cstring(s: &str) -> CString {
    // Strip any interior NULs so `CString::new` can never panic.
    if s.as_bytes().contains(&0) {
        let sanitized: Vec<u8> = s.bytes().filter(|&b| b != 0).collect();
        CString::new(sanitized).unwrap_or_else(|_| CString::default())
    } else {
        CString::new(s).unwrap_or_else(|_| CString::default())
    }
}

fn alloc_sqlite_errmsg(msg: &str) -> *mut c_char {
    make_cstring(msg).into_raw()
}

fn map_sql_error(err: &SqlError) -> c_int {
    match err {
        SqlError::Syntax(_) | SqlError::Bind(_) | SqlError::Exec(_) => SQLITE_ERROR,
        SqlError::Constraint(_) => SQLITE_CONSTRAINT,
        SqlError::Corrupt(_) => SQLITE_CORRUPT,
        SqlError::TxState(_) => SQLITE_MISUSE,
        SqlError::Core(core_err) => match core_err {
            vsqlite_core::Error::Corrupt | vsqlite_core::Error::UnexpectedEof => SQLITE_CORRUPT,
            vsqlite_core::Error::InvalidHeader => SQLITE_NOTADB,
            vsqlite_core::Error::Io(_) => SQLITE_IOERR,
        },
        SqlError::Pager(_) => SQLITE_IOERR,
    }
}

fn is_write_bound_stmt(bound: &BoundStatement) -> bool {
    matches!(
        bound,
        BoundStatement::Insert(_)
            | BoundStatement::Update(_)
            | BoundStatement::Delete(_)
            | BoundStatement::CreateTable(_)
            | BoundStatement::DropTable(_)
            | BoundStatement::CreateIndex(_)
            | BoundStatement::DropIndex(_)
    )
}

fn initial_columns_for_bound(bound: &BoundStatement) -> Vec<CString> {
    match bound {
        BoundStatement::Select(sel) => sel
            .projections
            .iter()
            .map(|p| make_cstring(&p.name))
            .collect(),
        BoundStatement::ExplainQueryPlan(_) => ["id", "parent", "notused", "detail"]
            .into_iter()
            .map(make_cstring)
            .collect(),
        BoundStatement::Pragma(p) => match p.name.to_ascii_lowercase().as_str() {
            "journal_mode" => vec![make_cstring("journal_mode")],
            "table_info" => ["cid", "name", "type", "notnull", "dflt_value", "pk"]
                .into_iter()
                .map(make_cstring)
                .collect(),
            "integrity_check" => vec![make_cstring("integrity_check")],
            _ => Vec::new(),
        },
        _ => Vec::new(),
    }
}

/// Calls a custom C destructor if `destructor` is neither `SQLITE_STATIC` nor `SQLITE_TRANSIENT`.
///
/// # Safety
/// Caller must ensure `destructor`, when not one of the two sentinels, is a valid
/// `void (*)(void *)` function pointer and `ptr` is valid to pass to it.
unsafe fn invoke_custom_destructor(destructor: sqlite3_destructor_type, ptr: *mut c_void) {
    if destructor != SQLITE_STATIC && destructor != SQLITE_TRANSIENT {
        let dtor: unsafe extern "C" fn(*mut c_void) = std::mem::transmute(destructor);
        dtor(ptr);
    }
}

fn parse_leading_i64(s: &str) -> i64 {
    let trimmed = s.trim_start();
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() {
        return 0;
    }
    let mut i = 0usize;
    if bytes[0] == b'+' || bytes[0] == b'-' {
        i = 1;
    }
    let start_digits = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == start_digits {
        return 0;
    }
    trimmed[..i].parse::<i64>().unwrap_or(0)
}

fn parse_leading_f64(s: &str) -> f64 {
    let trimmed = s.trim_start();
    if trimmed.is_empty() {
        return 0.0;
    }
    if let Ok(v) = trimmed.parse::<f64>() {
        return if v.is_nan() { 0.0 } else { v };
    }
    let bytes = trimmed.as_bytes();
    let mut end = bytes.len();
    while end > 0 {
        if let Ok(v) = trimmed[..end].parse::<f64>() {
            return if v.is_nan() { 0.0 } else { v };
        }
        end -= 1;
    }
    0.0
}

fn value_to_i64(val: &Value) -> i64 {
    match val {
        Value::Null => 0,
        Value::Integer(i) => *i,
        Value::Real(r) => *r as i64,
        Value::Text(s) => parse_leading_i64(s),
        Value::Blob(b) => std::str::from_utf8(b).map(parse_leading_i64).unwrap_or(0),
    }
}

fn value_to_f64(val: &Value) -> f64 {
    match val {
        Value::Null => 0.0,
        Value::Integer(i) => *i as f64,
        Value::Real(r) => *r,
        Value::Text(s) => parse_leading_f64(s),
        Value::Blob(b) => std::str::from_utf8(b)
            .map(parse_leading_f64)
            .unwrap_or(0.0),
    }
}

fn value_to_text_bytes(val: &Value) -> Option<Vec<u8>> {
    match val {
        Value::Null => None,
        Value::Integer(i) => Some(i.to_string().into_bytes()),
        Value::Real(r) => Some(r.to_string().into_bytes()),
        Value::Text(s) => Some(s.as_bytes().to_vec()),
        Value::Blob(b) => Some(b.clone()),
    }
}

// ---------------------------------------------------------------------------
// Connection API
// ---------------------------------------------------------------------------

/// Opens (or creates) a SQLite3 database connection with default `READWRITE | CREATE` flags.
///
/// # Safety
/// `filename` must be a valid NUL-terminated C string (or NULL, which returns `SQLITE_MISUSE`),
/// and `pp_db` must be a valid writable pointer (or NULL, which returns `SQLITE_MISUSE`).
#[no_mangle]
pub unsafe extern "C" fn sqlite3_open(
    filename: *const c_char,
    pp_db: *mut *mut sqlite3,
) -> c_int {
    sqlite3_open_v2(
        filename,
        pp_db,
        SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE,
        ptr::null(),
    )
}

/// Opens a SQLite3 database connection with explicit open flags.
///
/// # Safety
/// `filename` must be a valid NUL-terminated C string (or NULL), `pp_db` must be a valid
/// writable pointer (or NULL), and `z_vfs` is ignored (may be NULL).
#[no_mangle]
pub unsafe extern "C" fn sqlite3_open_v2(
    filename: *const c_char,
    pp_db: *mut *mut sqlite3,
    flags: c_int,
    _z_vfs: *const c_char,
) -> c_int {
    ffi_guard_rc(|| {
        if pp_db.is_null() {
            return SQLITE_MISUSE;
        }
        *pp_db = ptr::null_mut();

        if filename.is_null() || !validate_open_flags(flags) {
            return SQLITE_MISUSE;
        }

        let Ok(path_str) = CStr::from_ptr(filename).to_str() else {
            return SQLITE_CANTOPEN;
        };

        let readonly = (flags & SQLITE_OPEN_READONLY) != 0;
        let create = (flags & SQLITE_OPEN_CREATE) != 0;
        let is_memory =
            (flags & SQLITE_OPEN_MEMORY) != 0 || path_str.is_empty() || path_str == ":memory:";

        let backend_res = if is_memory {
            Connection::<SharedSimDisk>::open_in_memory().map(ConnBackend::Memory)
        } else {
            let p = Path::new(path_str);
            if !create && !p.exists() {
                return SQLITE_CANTOPEN;
            }
            Connection::<PosixFile>::open(p).map(ConnBackend::File)
        };

        match backend_res {
            Ok(backend) => {
                let handle = Box::new(sqlite3::new(backend, readonly));
                *pp_db = Box::into_raw(handle);
                SQLITE_OK
            }
            Err(SqlError::Core(vsqlite_core::Error::Io(_))) => SQLITE_CANTOPEN,
            Err(err) => map_sql_error(&err),
        }
    })
}

/// Closes a SQLite3 database connection. Returns `SQLITE_BUSY` if statements remain unfinalized.
///
/// # Safety
/// `db` must be NULL or a live pointer previously returned by [`sqlite3_open`] / [`sqlite3_open_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_close(db: *mut sqlite3) -> c_int {
    ffi_guard_rc(|| {
        if db.is_null() {
            return SQLITE_OK;
        }
        let conn = &mut *db;
        if conn.active_stmts > 0 {
            return conn.set_error(SQLITE_BUSY, "unable to close due to unfinalized statements");
        }
        drop(Box::from_raw(db));
        SQLITE_OK
    })
}

/// Closes a SQLite3 database connection, deferring deallocation if statements remain unfinalized.
///
/// # Safety
/// `db` must be NULL or a live pointer previously returned by [`sqlite3_open`] / [`sqlite3_open_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_close_v2(db: *mut sqlite3) -> c_int {
    ffi_guard_rc(|| {
        if db.is_null() {
            return SQLITE_OK;
        }
        let conn = &mut *db;
        if conn.active_stmts == 0 {
            drop(Box::from_raw(db));
        } else {
            conn.zombie = true;
        }
        SQLITE_OK
    })
}

/// Returns the most recent error code for `db` (or `SQLITE_MISUSE` if `db` is NULL).
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_errcode(db: *mut sqlite3) -> c_int {
    ffi_guard_rc(|| {
        if db.is_null() {
            return SQLITE_MISUSE;
        }
        (*db).last_errcode
    })
}

/// Returns the most recent extended error code for `db` (or `SQLITE_MISUSE` if `db` is NULL).
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_extended_errcode(db: *mut sqlite3) -> c_int {
    sqlite3_errcode(db)
}

/// Returns a NUL-terminated English description of the most recent error on `db`.
/// The pointer remains valid until the next mutating API call on `db` or `sqlite3_close(db)`.
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_errmsg(db: *mut sqlite3) -> *const c_char {
    ffi_guard_or(INTERNAL_PANIC_ERRMSG.as_ptr().cast::<c_char>(), || {
        if db.is_null() {
            return NULL_DB_ERRMSG.as_ptr().cast::<c_char>();
        }
        (*db).last_errmsg.as_ptr()
    })
}

/// Returns the number of rows modified by the most recent `INSERT`, `UPDATE`, or `DELETE`.
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_changes(db: *mut sqlite3) -> c_int {
    ffi_guard_or(0, || {
        if db.is_null() {
            return 0;
        }
        i64_to_c_int_saturating((*db).last_changes)
    })
}

/// Returns the total number of rows modified since the connection was opened.
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_total_changes(db: *mut sqlite3) -> c_int {
    ffi_guard_or(0, || {
        if db.is_null() {
            return 0;
        }
        i64_to_c_int_saturating((*db).total_changes)
    })
}

/// Returns the rowid of the most recent successful `INSERT` on `db`.
///
/// # Safety
/// `db` must be NULL or a live `sqlite3` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_last_insert_rowid(db: *mut sqlite3) -> sqlite3_int64 {
    ffi_guard_or(0, || {
        if db.is_null() {
            return 0;
        }
        (*db).last_insert_rowid
    })
}

/// Executes one or more `;`-separated SQL statements, invoking `callback` for each result row.
///
/// # Safety
/// `db` must be a live `sqlite3` pointer (or NULL -> `SQLITE_MISUSE`), `sql` must be a valid
/// NUL-terminated UTF-8 string (or NULL -> `SQLITE_MISUSE`), and `errmsg` if non-NULL must
/// point to writable memory where an error string (freed via [`sqlite3_free`]) may be stored.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_exec(
    db: *mut sqlite3,
    sql: *const c_char,
    callback: sqlite3_callback,
    arg: *mut c_void,
    errmsg: *mut *mut c_char,
) -> c_int {
    ffi_guard_rc(|| {
        if !errmsg.is_null() {
            *errmsg = ptr::null_mut();
        }
        if db.is_null() || sql.is_null() {
            return SQLITE_MISUSE;
        }
        let conn = &mut *db;
        let Ok(mut remaining) = CStr::from_ptr(sql).to_str() else {
            let msg = "SQL string is not valid UTF-8";
            if !errmsg.is_null() {
                *errmsg = alloc_sqlite_errmsg(msg);
            }
            return conn.set_error(SQLITE_ERROR, msg);
        };

        conn.set_ok();

        while !remaining.is_empty() {
            let (stmt_str, tail_offset) = sql_first_statement_end(remaining);
            remaining = &remaining[tail_offset..];
            let trimmed = stmt_str.trim();
            if trimmed.is_empty() {
                continue;
            }

            if conn.readonly {
                if let Ok(stmts) = parse_sql(trimmed) {
                    if let Some(first) = stmts.first() {
                        if let Ok((bound, _)) = bind_statement(first, conn.backend.catalog()) {
                            if is_write_bound_stmt(&bound) {
                                let msg = "attempt to write a readonly database";
                                if !errmsg.is_null() {
                                    *errmsg = alloc_sqlite_errmsg(msg);
                                }
                                return conn.set_error(SQLITE_READONLY, msg);
                            }
                        }
                    }
                }
            }

            match conn.backend.execute_params(trimmed, &[]) {
                Ok(ExecResult::Modify {
                    rows_affected,
                    last_insert_rowid,
                }) => {
                    conn.record_modify(rows_affected, last_insert_rowid);
                }
                Ok(ExecResult::Query(q)) => {
                    if let Some(cb) = callback {
                        let col_names: Vec<CString> =
                            q.columns.iter().map(|c| make_cstring(c)).collect();
                        let mut col_ptrs: Vec<*mut c_char> = col_names
                            .iter()
                            .map(|c| c.as_ptr() as *mut c_char)
                            .collect();
                        let n_cols = usize_to_c_int_saturating(col_ptrs.len());

                        for row in &q.rows {
                            let row_cstrs: Vec<Option<CString>> = row
                                .iter()
                                .map(|v| {
                                    value_to_text_bytes(v).map(|bytes| {
                                        let s = String::from_utf8_lossy(&bytes);
                                        make_cstring(&s)
                                    })
                                })
                                .collect();
                            let mut val_ptrs: Vec<*mut c_char> = row_cstrs
                                .iter()
                                .map(|opt| match opt {
                                    Some(cs) => cs.as_ptr() as *mut c_char,
                                    None => ptr::null_mut(),
                                })
                                .collect();

                            let cb_rc = cb(
                                arg,
                                n_cols,
                                val_ptrs.as_mut_ptr(),
                                col_ptrs.as_mut_ptr(),
                            );
                            if cb_rc != 0 {
                                let msg = "query aborted";
                                if !errmsg.is_null() {
                                    *errmsg = alloc_sqlite_errmsg(msg);
                                }
                                return conn.set_error(SQLITE_ABORT, msg);
                            }
                        }
                    }
                }
                Ok(ExecResult::Ddl | ExecResult::Transaction) => {}
                Err(err) => {
                    let rc = map_sql_error(&err);
                    let msg = err.to_string();
                    if !errmsg.is_null() {
                        *errmsg = alloc_sqlite_errmsg(&msg);
                    }
                    return conn.set_error(rc, &msg);
                }
            }
        }

        SQLITE_OK
    })
}

/// Frees a string or memory buffer allocated by `vsqlite-capi` (such as `errmsg` from [`sqlite3_exec`]).
///
/// # Safety
/// `ptr` must be NULL or a pointer previously allocated by `vsqlite-capi` (e.g., `sqlite3_exec` `errmsg`).
#[no_mangle]
pub unsafe extern "C" fn sqlite3_free(ptr: *mut c_void) {
    ffi_guard_or((), || {
        if !ptr.is_null() {
            drop(CString::from_raw(ptr.cast::<c_char>()));
        }
    });
}

// ---------------------------------------------------------------------------
// Prepared Statement API
// ---------------------------------------------------------------------------

/// Compiles the first SQL statement in `z_sql` into a prepared statement handle.
///
/// # Safety
/// `db` must be a live `sqlite3` pointer, `z_sql` must point to at least `n_byte` readable
/// bytes (or a NUL-terminated string when `n_byte < 0`), `pp_stmt` must be writable, and
/// `pz_tail` (if non-NULL) must be writable.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_prepare_v2(
    db: *mut sqlite3,
    z_sql: *const c_char,
    n_byte: c_int,
    pp_stmt: *mut *mut sqlite3_stmt,
    pz_tail: *mut *const c_char,
) -> c_int {
    ffi_guard_rc(|| {
        if !pp_stmt.is_null() {
            *pp_stmt = ptr::null_mut();
        }
        if !pz_tail.is_null() {
            *pz_tail = ptr::null();
        }
        if db.is_null() || pp_stmt.is_null() || z_sql.is_null() {
            return SQLITE_MISUSE;
        }

        let conn = &mut *db;

        let raw_bytes: &[u8] = match cstr_byte_len_guard(n_byte) {
            CStrLenSpec::NullTerminated => CStr::from_ptr(z_sql).to_bytes(),
            CStrLenSpec::Bounded(max_len) => {
                if max_len == 0 {
                    &[]
                } else {
                    let slice = std::slice::from_raw_parts(z_sql.cast::<u8>(), max_len);
                    let eff_len = bounded_cstr_prefix_len(slice, max_len);
                    &slice[..eff_len]
                }
            }
        };

        let Ok(sql_str) = std::str::from_utf8(raw_bytes) else {
            return conn.set_error(SQLITE_ERROR, "SQL input is not valid UTF-8");
        };

        let (stmt_str, tail_offset) = sql_first_statement_end(sql_str);
        if !pz_tail.is_null() {
            *pz_tail = z_sql.add(tail_offset);
        }

        let trimmed = stmt_str.trim();
        if trimmed.is_empty() {
            conn.set_ok();
            return SQLITE_OK;
        }

        let stmts = match parse_sql(trimmed) {
            Ok(s) => s,
            Err(err) => {
                let rc = map_sql_error(&err);
                return conn.set_error(rc, &err.to_string());
            }
        };

        let Some(first_stmt) = stmts.first() else {
            conn.set_ok();
            return SQLITE_OK;
        };

        let (bound, param_count) = match bind_statement(first_stmt, conn.backend.catalog()) {
            Ok(b) => b,
            Err(err) => {
                let rc = map_sql_error(&err);
                return conn.set_error(rc, &err.to_string());
            }
        };

        let is_write = is_write_bound_stmt(&bound);
        let columns = initial_columns_for_bound(&bound);

        conn.active_stmts += 1;
        conn.set_ok();

        let prepared = Box::new(sqlite3_stmt {
            db,
            sql: trimmed.to_owned(),
            is_write,
            params: vec![Value::Null; param_count],
            columns,
            rows: Vec::new(),
            row_index: None,
            executed: false,
            done: false,
            last_rc: SQLITE_OK,
            col_text_cache: Vec::new(),
        });
        *pp_stmt = Box::into_raw(prepared);
        SQLITE_OK
    })
}

/// Evaluates the prepared statement, returning `SQLITE_ROW`, `SQLITE_DONE`, or an error code.
///
/// # Safety
/// `p_stmt` must be NULL or a live pointer returned by [`sqlite3_prepare_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_step(p_stmt: *mut sqlite3_stmt) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_MISUSE;
        }
        let stmt = &mut *p_stmt;
        if stmt.db.is_null() {
            return SQLITE_MISUSE;
        }

        if stmt.done {
            return SQLITE_DONE;
        }

        if !stmt.executed {
            stmt.executed = true;
            stmt.col_text_cache.clear();

            let conn = &mut *stmt.db;
            if conn.readonly && stmt.is_write {
                stmt.done = true;
                stmt.last_rc = conn.set_error(
                    SQLITE_READONLY,
                    "attempt to write a readonly database",
                );
                return stmt.last_rc;
            }

            match conn.backend.execute_params(&stmt.sql, &stmt.params) {
                Ok(ExecResult::Query(q)) => {
                    conn.set_ok();
                    stmt.columns = q.columns.iter().map(|c| make_cstring(c)).collect();
                    stmt.rows = q.rows;
                    if stmt.rows.is_empty() {
                        stmt.row_index = None;
                        stmt.done = true;
                        stmt.last_rc = SQLITE_OK;
                        SQLITE_DONE
                    } else {
                        let col_count = stmt.rows[0].len();
                        stmt.col_text_cache = vec![None; col_count];
                        stmt.row_index = Some(0);
                        stmt.last_rc = SQLITE_OK;
                        SQLITE_ROW
                    }
                }
                Ok(ExecResult::Modify {
                    rows_affected,
                    last_insert_rowid,
                }) => {
                    conn.set_ok();
                    conn.record_modify(rows_affected, last_insert_rowid);
                    stmt.done = true;
                    stmt.last_rc = SQLITE_OK;
                    SQLITE_DONE
                }
                Ok(ExecResult::Ddl | ExecResult::Transaction) => {
                    conn.set_ok();
                    stmt.done = true;
                    stmt.last_rc = SQLITE_OK;
                    SQLITE_DONE
                }
                Err(err) => {
                    let rc = map_sql_error(&err);
                    conn.set_error(rc, &err.to_string());
                    stmt.done = true;
                    stmt.last_rc = rc;
                    rc
                }
            }
        } else {
            stmt.col_text_cache.clear();
            let next_idx = stmt.row_index.map_or(0, |i| i + 1);
            if next_idx < stmt.rows.len() {
                let col_count = stmt.rows[next_idx].len();
                stmt.col_text_cache = vec![None; col_count];
                stmt.row_index = Some(next_idx);
                SQLITE_ROW
            } else {
                stmt.row_index = None;
                stmt.done = true;
                SQLITE_DONE
            }
        }
    })
}

/// Resets a prepared statement back to its initial state ready to be re-executed.
/// Parameter bindings are preserved (use [`sqlite3_clear_bindings`] to clear them).
///
/// # Safety
/// `p_stmt` must be NULL or a live pointer returned by [`sqlite3_prepare_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_reset(p_stmt: *mut sqlite3_stmt) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_OK;
        }
        let stmt = &mut *p_stmt;
        stmt.executed = false;
        stmt.done = false;
        stmt.row_index = None;
        stmt.rows.clear();
        stmt.col_text_cache.clear();
        let rc = stmt.last_rc;
        stmt.last_rc = SQLITE_OK;
        rc
    })
}

/// Destroys a prepared statement handle and releases all associated resources.
///
/// # Safety
/// `p_stmt` must be NULL or a live pointer returned by [`sqlite3_prepare_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_finalize(p_stmt: *mut sqlite3_stmt) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_OK;
        }
        let stmt = Box::from_raw(p_stmt);
        let rc = stmt.last_rc;
        let db_ptr = stmt.db;
        drop(stmt);

        if !db_ptr.is_null() {
            let conn = &mut *db_ptr;
            conn.active_stmts = conn.active_stmts.saturating_sub(1);
            if conn.zombie && conn.active_stmts == 0 {
                drop(Box::from_raw(db_ptr));
            }
        }
        rc
    })
}

/// Resets all bound parameters on `p_stmt` back to `NULL`.
///
/// # Safety
/// `p_stmt` must be NULL or a live pointer returned by [`sqlite3_prepare_v2`].
#[no_mangle]
pub unsafe extern "C" fn sqlite3_clear_bindings(p_stmt: *mut sqlite3_stmt) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_MISUSE;
        }
        let stmt = &mut *p_stmt;
        stmt.params.fill(Value::Null);
        SQLITE_OK
    })
}

// ---------------------------------------------------------------------------
// Parameter Binding API (1-based parameter indices)
// ---------------------------------------------------------------------------

unsafe fn bind_value(p_stmt: *mut sqlite3_stmt, idx: c_int, val: Value) -> c_int {
    if p_stmt.is_null() {
        return SQLITE_MISUSE;
    }
    let stmt = &mut *p_stmt;
    let Some(zero_idx) = bind_index_to_zero_based(idx, stmt.params.len()) else {
        if !stmt.db.is_null() {
            (*stmt.db).set_error(SQLITE_RANGE, "column index out of range");
        }
        return SQLITE_RANGE;
    };
    stmt.params[zero_idx] = val;
    SQLITE_OK
}

/// Binds `NULL` to 1-based parameter `idx`.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_null(p_stmt: *mut sqlite3_stmt, idx: c_int) -> c_int {
    ffi_guard_rc(|| bind_value(p_stmt, idx, Value::Null))
}

/// Binds a 32-bit signed integer to 1-based parameter `idx`.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_int(
    p_stmt: *mut sqlite3_stmt,
    idx: c_int,
    val: c_int,
) -> c_int {
    ffi_guard_rc(|| bind_value(p_stmt, idx, Value::Integer(i64::from(val))))
}

/// Binds a 64-bit signed integer to 1-based parameter `idx`.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_int64(
    p_stmt: *mut sqlite3_stmt,
    idx: c_int,
    val: sqlite3_int64,
) -> c_int {
    ffi_guard_rc(|| bind_value(p_stmt, idx, Value::Integer(val)))
}

/// Binds an IEEE-754 64-bit float to 1-based parameter `idx` (`NaN` normalizes to `NULL`).
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_double(
    p_stmt: *mut sqlite3_stmt,
    idx: c_int,
    val: c_double,
) -> c_int {
    ffi_guard_rc(|| bind_value(p_stmt, idx, Value::from_f64(val)))
}

/// Binds a UTF-8 text string to 1-based parameter `idx`.
///
/// If `val` is NULL, binds `NULL`. If `n_byte < 0`, reads up to the first NUL terminator.
/// Both `SQLITE_STATIC` and `SQLITE_TRANSIENT` make a safe private copy; custom destructors
/// are invoked after copying.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer; `val`, if non-NULL, must point
/// to readable memory of at least `n_byte` bytes (or a NUL-terminated C string when `n_byte < 0`).
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_text(
    p_stmt: *mut sqlite3_stmt,
    idx: c_int,
    val: *const c_char,
    n_byte: c_int,
    destructor: sqlite3_destructor_type,
) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_MISUSE;
        }
        if val.is_null() {
            return bind_value(p_stmt, idx, Value::Null);
        }

        let copied_bytes: Vec<u8> = match cstr_byte_len_guard(n_byte) {
            CStrLenSpec::NullTerminated => CStr::from_ptr(val).to_bytes().to_vec(),
            CStrLenSpec::Bounded(len) => {
                if len == 0 {
                    Vec::new()
                } else {
                    let slice = std::slice::from_raw_parts(val.cast::<u8>(), len);
                    match copy_transient_bytes(slice, n_byte) {
                        Some(v) => v,
                        None => return SQLITE_MISUSE,
                    }
                }
            }
        };

        invoke_custom_destructor(destructor, val as *mut c_void);

        let Ok(text) = String::from_utf8(copied_bytes) else {
            let stmt = &mut *p_stmt;
            if !stmt.db.is_null() {
                (*stmt.db).set_error(SQLITE_ERROR, "bound TEXT is not valid UTF-8");
            }
            return SQLITE_ERROR;
        };

        bind_value(p_stmt, idx, Value::Text(text))
    })
}

/// Binds a binary BLOB of `n_byte` bytes to 1-based parameter `idx`.
///
/// If `val` is NULL, binds `NULL`. Negative `n_byte` returns `SQLITE_MISUSE`.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer; `val`, if non-NULL, must point
/// to at least `n_byte` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_bind_blob(
    p_stmt: *mut sqlite3_stmt,
    idx: c_int,
    val: *const c_void,
    n_byte: c_int,
    destructor: sqlite3_destructor_type,
) -> c_int {
    ffi_guard_rc(|| {
        if p_stmt.is_null() {
            return SQLITE_MISUSE;
        }
        if val.is_null() {
            return bind_value(p_stmt, idx, Value::Null);
        }
        let Some(len) = slice_len_guard(n_byte) else {
            return SQLITE_MISUSE;
        };

        let copied = if len == 0 {
            Vec::new()
        } else {
            let slice = std::slice::from_raw_parts(val.cast::<u8>(), len);
            match copy_transient_bytes(slice, n_byte) {
                Some(v) => v,
                None => return SQLITE_MISUSE,
            }
        };

        invoke_custom_destructor(destructor, val as *mut c_void);

        bind_value(p_stmt, idx, Value::Blob(copied))
    })
}

// ---------------------------------------------------------------------------
// Result Column Inspection API (0-based column indices)
// ---------------------------------------------------------------------------

/// Returns the number of columns in the result set of `p_stmt` (or `0` if NULL/non-query).
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_count(p_stmt: *mut sqlite3_stmt) -> c_int {
    ffi_guard_or(0, || {
        if p_stmt.is_null() {
            return 0;
        }
        usize_to_c_int_saturating((*p_stmt).columns.len())
    })
}

/// Returns the NUL-terminated name of 0-based column `i_col` (or NULL if out of range).
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_name(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> *const c_char {
    ffi_guard_or(ptr::null(), || {
        if p_stmt.is_null() {
            return ptr::null();
        }
        let stmt = &*p_stmt;
        let Some(idx) = col_index_guard(i_col, stmt.columns.len()) else {
            return ptr::null();
        };
        stmt.columns[idx].as_ptr()
    })
}

/// Returns the SQLite3 storage-class type code (`SQLITE_INTEGER`, `SQLITE_FLOAT`,
/// `SQLITE_TEXT`, `SQLITE_BLOB`, or `SQLITE_NULL`) for column `i_col` of the current row.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_type(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> c_int {
    ffi_guard_or(SQLITE_NULL, || {
        if p_stmt.is_null() {
            return SQLITE_NULL;
        }
        match (*p_stmt).current_value(i_col) {
            Some(Value::Integer(_)) => SQLITE_INTEGER,
            Some(Value::Real(r)) if !r.is_nan() => SQLITE_FLOAT,
            Some(Value::Text(_)) => SQLITE_TEXT,
            Some(Value::Blob(_)) => SQLITE_BLOB,
            Some(Value::Null) | Some(Value::Real(_)) | None => SQLITE_NULL,
        }
    })
}

/// Returns column `i_col` of the current row as a 32-bit signed integer.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_int(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> c_int {
    ffi_guard_or(0, || {
        if p_stmt.is_null() {
            return 0;
        }
        match (*p_stmt).current_value(i_col) {
            Some(v) => i64_to_c_int_saturating(value_to_i64(v)),
            None => 0,
        }
    })
}

/// Returns column `i_col` of the current row as a 64-bit signed integer.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_int64(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> sqlite3_int64 {
    ffi_guard_or(0, || {
        if p_stmt.is_null() {
            return 0;
        }
        match (*p_stmt).current_value(i_col) {
            Some(v) => value_to_i64(v),
            None => 0,
        }
    })
}

/// Returns column `i_col` of the current row as an IEEE-754 64-bit float.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_double(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> c_double {
    ffi_guard_or(0.0, || {
        if p_stmt.is_null() {
            return 0.0;
        }
        match (*p_stmt).current_value(i_col) {
            Some(v) => value_to_f64(v),
            None => 0.0,
        }
    })
}

/// Returns a pointer to a cached NUL-terminated UTF-8 representation of column `i_col`.
/// Returns NULL if the column value is `NULL` or out of range.
/// The pointer remains valid until the next `sqlite3_step`, `sqlite3_reset`, or `sqlite3_finalize`.
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_text(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> *const c_uchar {
    ffi_guard_or(ptr::null(), || {
        if p_stmt.is_null() {
            return ptr::null();
        }
        let stmt = &mut *p_stmt;
        let Some(row_idx) = stmt.row_index else {
            return ptr::null();
        };
        let Some(row) = stmt.rows.get(row_idx) else {
            return ptr::null();
        };
        let Some(col_idx) = col_index_guard(i_col, row.len()) else {
            return ptr::null();
        };
        let Some(bytes) = value_to_text_bytes(&row[col_idx]) else {
            return ptr::null();
        };

        if stmt.col_text_cache[col_idx].is_none() {
            stmt.col_text_cache[col_idx] = Some(nul_terminated_bytes(&bytes));
        }
        match stmt.col_text_cache[col_idx].as_deref() {
            Some(buf) => buf.as_ptr(),
            None => ptr::null(),
        }
    })
}

/// Returns a pointer to the raw bytes of column `i_col` (or NULL for `NULL` / zero-length BLOB).
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_blob(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> *const c_void {
    ffi_guard_or(ptr::null(), || {
        if p_stmt.is_null() {
            return ptr::null();
        }
        let stmt = &mut *p_stmt;
        let Some(row_idx) = stmt.row_index else {
            return ptr::null();
        };
        let Some(row) = stmt.rows.get(row_idx) else {
            return ptr::null();
        };
        let Some(col_idx) = col_index_guard(i_col, row.len()) else {
            return ptr::null();
        };
        match &row[col_idx] {
            Value::Null => ptr::null(),
            Value::Blob(b) => {
                if b.is_empty() {
                    ptr::null()
                } else {
                    b.as_ptr().cast::<c_void>()
                }
            }
            Value::Text(s) => {
                if s.is_empty() {
                    ptr::null()
                } else {
                    s.as_bytes().as_ptr().cast::<c_void>()
                }
            }
            other @ (Value::Integer(_) | Value::Real(_)) => {
                let Some(bytes) = value_to_text_bytes(other) else {
                    return ptr::null();
                };
                if bytes.is_empty() {
                    return ptr::null();
                }
                if stmt.col_text_cache[col_idx].is_none() {
                    stmt.col_text_cache[col_idx] = Some(nul_terminated_bytes(&bytes));
                }
                match stmt.col_text_cache[col_idx].as_deref() {
                    Some(buf) => buf.as_ptr().cast::<c_void>(),
                    None => ptr::null(),
                }
            }
        }
    })
}

/// Returns the byte length of column `i_col` (excluding any trailing NUL terminator).
///
/// # Safety
/// `p_stmt` must be NULL or a live `sqlite3_stmt` pointer.
#[no_mangle]
pub unsafe extern "C" fn sqlite3_column_bytes(
    p_stmt: *mut sqlite3_stmt,
    i_col: c_int,
) -> c_int {
    ffi_guard_or(0, || {
        if p_stmt.is_null() {
            return 0;
        }
        match (*p_stmt).current_value(i_col) {
            Some(Value::Null) | None => 0,
            Some(Value::Blob(b)) => usize_to_c_int_saturating(b.len()),
            Some(Value::Text(s)) => usize_to_c_int_saturating(s.len()),
            Some(other) => value_to_text_bytes(other)
                .map(|b| usize_to_c_int_saturating(b.len()))
                .unwrap_or(0),
        }
    })
}

// ---------------------------------------------------------------------------
// Comprehensive FFI Unit Tests (Miri-compatible: 0 UB, 0 leaks)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::{CStr, CString};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn miri_null_pointer_and_negative_length_guards() {
        unsafe {
            assert_eq!(sqlite3_open(ptr::null(), ptr::null_mut()), SQLITE_MISUSE);
            let mut db: *mut sqlite3 = ptr::null_mut();
            assert_eq!(sqlite3_open(ptr::null(), &mut db), SQLITE_MISUSE);
            assert!(db.is_null());

            let mem = CString::new(":memory:").unwrap();
            assert_eq!(
                sqlite3_open_v2(
                    mem.as_ptr(),
                    &mut db,
                    SQLITE_OPEN_READONLY | SQLITE_OPEN_READWRITE,
                    ptr::null(),
                ),
                SQLITE_MISUSE
            );
            assert!(db.is_null());

            assert_eq!(sqlite3_close(ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_close_v2(ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_errcode(ptr::null_mut()), SQLITE_MISUSE);
            assert_eq!(sqlite3_extended_errcode(ptr::null_mut()), SQLITE_MISUSE);
            assert!(!sqlite3_errmsg(ptr::null_mut()).is_null());
            assert_eq!(sqlite3_changes(ptr::null_mut()), 0);
            assert_eq!(sqlite3_total_changes(ptr::null_mut()), 0);
            assert_eq!(sqlite3_last_insert_rowid(ptr::null_mut()), 0);
            assert_eq!(
                sqlite3_exec(ptr::null_mut(), ptr::null(), None, ptr::null_mut(), ptr::null_mut()),
                SQLITE_MISUSE
            );
            sqlite3_free(ptr::null_mut());

            assert_eq!(
                sqlite3_prepare_v2(
                    ptr::null_mut(),
                    ptr::null(),
                    -1,
                    ptr::null_mut(),
                    ptr::null_mut()
                ),
                SQLITE_MISUSE
            );
            assert_eq!(sqlite3_step(ptr::null_mut()), SQLITE_MISUSE);
            assert_eq!(sqlite3_reset(ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_finalize(ptr::null_mut()), SQLITE_OK);
            assert_eq!(sqlite3_clear_bindings(ptr::null_mut()), SQLITE_MISUSE);
            assert_eq!(sqlite3_bind_null(ptr::null_mut(), 1), SQLITE_MISUSE);
            assert_eq!(sqlite3_bind_int(ptr::null_mut(), 1, 7), SQLITE_MISUSE);
            assert_eq!(sqlite3_bind_int64(ptr::null_mut(), 1, 7), SQLITE_MISUSE);
            assert_eq!(sqlite3_bind_double(ptr::null_mut(), 1, 1.5), SQLITE_MISUSE);
            assert_eq!(
                sqlite3_bind_text(ptr::null_mut(), 1, ptr::null(), -1, SQLITE_STATIC),
                SQLITE_MISUSE
            );
            assert_eq!(
                sqlite3_bind_blob(ptr::null_mut(), 1, ptr::null(), -1, SQLITE_STATIC),
                SQLITE_MISUSE
            );
            assert_eq!(sqlite3_column_count(ptr::null_mut()), 0);
            assert!(sqlite3_column_name(ptr::null_mut(), 0).is_null());
            assert_eq!(sqlite3_column_type(ptr::null_mut(), 0), SQLITE_NULL);
            assert_eq!(sqlite3_column_int(ptr::null_mut(), 0), 0);
            assert_eq!(sqlite3_column_int64(ptr::null_mut(), 0), 0);
            assert_eq!(sqlite3_column_double(ptr::null_mut(), 0), 0.0);
            assert!(sqlite3_column_text(ptr::null_mut(), 0).is_null());
            assert!(sqlite3_column_blob(ptr::null_mut(), 0).is_null());
            assert_eq!(sqlite3_column_bytes(ptr::null_mut(), 0), 0);
        }
    }

    #[test]
    fn miri_in_memory_prepared_statement_and_bindings_roundtrip() {
        unsafe {
            let mut db: *mut sqlite3 = ptr::null_mut();
            let mem = CString::new(":memory:").unwrap();
            assert_eq!(sqlite3_open(mem.as_ptr(), &mut db), SQLITE_OK);
            assert!(!db.is_null());

            let ddl = CString::new(
                "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL, score REAL, data BLOB, note TEXT);",
            )
            .unwrap();
            let mut errmsg: *mut c_char = ptr::null_mut();
            assert_eq!(
                sqlite3_exec(db, ddl.as_ptr(), None, ptr::null_mut(), &mut errmsg),
                SQLITE_OK
            );
            assert!(errmsg.is_null());

            // Prepare INSERT with 5 positional parameters and pzTail check.
            let ins_sql = CString::new(
                "INSERT INTO items (id, name, score, data, note) VALUES (?, ?, ?, ?, ?); SELECT 1;",
            )
            .unwrap();
            let mut stmt: *mut sqlite3_stmt = ptr::null_mut();
            let mut tail: *const c_char = ptr::null();
            assert_eq!(
                sqlite3_prepare_v2(db, ins_sql.as_ptr(), -1, &mut stmt, &mut tail),
                SQLITE_OK
            );
            assert!(!stmt.is_null());
            assert_eq!(CStr::from_ptr(tail).to_str().unwrap(), " SELECT 1;");

            // Negative blob length returns SQLITE_MISUSE.
            let blob = [0xDEu8, 0xAD, 0xBE, 0xEF];
            assert_eq!(
                sqlite3_bind_blob(
                    stmt,
                    4,
                    blob.as_ptr().cast::<c_void>(),
                    -5,
                    SQLITE_TRANSIENT,
                ),
                SQLITE_MISUSE
            );
            // Out-of-range parameter index returns SQLITE_RANGE.
            assert_eq!(sqlite3_bind_int(stmt, 0, 1), SQLITE_RANGE);
            assert_eq!(sqlite3_bind_int(stmt, 6, 1), SQLITE_RANGE);

            // Row 1 using SQLITE_TRANSIENT (mutated immediately after bind).
            let mut transient_name = *b"alpha\0";
            assert_eq!(sqlite3_bind_int64(stmt, 1, 10), SQLITE_OK);
            assert_eq!(
                sqlite3_bind_text(
                    stmt,
                    2,
                    transient_name.as_ptr().cast::<c_char>(),
                    5,
                    SQLITE_TRANSIENT,
                ),
                SQLITE_OK
            );
            transient_name[0] = b'Z'; // Mutate caller buffer to verify private copy.
            assert_eq!(transient_name[0], b'Z');
            assert_eq!(sqlite3_bind_double(stmt, 3, 98.5), SQLITE_OK);
            assert_eq!(
                sqlite3_bind_blob(
                    stmt,
                    4,
                    blob.as_ptr().cast::<c_void>(),
                    blob.len() as c_int,
                    SQLITE_TRANSIENT,
                ),
                SQLITE_OK
            );
            assert_eq!(sqlite3_bind_null(stmt, 5), SQLITE_OK);

            assert_eq!(sqlite3_step(stmt), SQLITE_DONE);
            assert_eq!(sqlite3_changes(db), 1);
            assert_eq!(sqlite3_total_changes(db), 1);
            assert_eq!(sqlite3_last_insert_rowid(db), 10);

            // Reset & rebind row 2 with custom destructor.
            assert_eq!(sqlite3_reset(stmt), SQLITE_OK);
            assert_eq!(sqlite3_clear_bindings(stmt), SQLITE_OK);

            static DTOR_CALLS: AtomicUsize = AtomicUsize::new(0);
            unsafe extern "C" fn test_dtor(p: *mut c_void) {
                DTOR_CALLS.fetch_add(1, Ordering::SeqCst);
                drop(Box::from_raw(p.cast::<[u8; 4]>()));
            }
            let heap_text = Box::into_raw(Box::new(*b"beta"));
            assert_eq!(sqlite3_bind_int(stmt, 1, 20), SQLITE_OK);
            assert_eq!(
                sqlite3_bind_text(
                    stmt,
                    2,
                    heap_text.cast::<c_char>(),
                    4,
                    test_dtor as *const c_void,
                ),
                SQLITE_OK
            );
            assert_eq!(DTOR_CALLS.load(Ordering::SeqCst), 1);
            assert_eq!(sqlite3_bind_double(stmt, 3, 42.25), SQLITE_OK);
            assert_eq!(sqlite3_bind_null(stmt, 4), SQLITE_OK);
            let note = CString::new("second row").unwrap();
            assert_eq!(
                sqlite3_bind_text(stmt, 5, note.as_ptr(), -1, SQLITE_STATIC),
                SQLITE_OK
            );
            assert_eq!(sqlite3_step(stmt), SQLITE_DONE);
            assert_eq!(sqlite3_total_changes(db), 2);
            assert_eq!(sqlite3_last_insert_rowid(db), 20);

            // Unfinalized statement causes sqlite3_close to return SQLITE_BUSY.
            assert_eq!(sqlite3_close(db), SQLITE_BUSY);
            assert_eq!(sqlite3_errcode(db), SQLITE_BUSY);

            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);

            // Query both rows and verify column metadata, types, values, and pointer stability.
            let sel_sql =
                CString::new("SELECT id, name, score, data, note FROM items ORDER BY id").unwrap();
            let mut qstmt: *mut sqlite3_stmt = ptr::null_mut();
            assert_eq!(
                sqlite3_prepare_v2(db, sel_sql.as_ptr(), -1, &mut qstmt, ptr::null_mut()),
                SQLITE_OK
            );
            assert_eq!(sqlite3_column_count(qstmt), 5);
            assert_eq!(
                CStr::from_ptr(sqlite3_column_name(qstmt, 0)).to_str().unwrap(),
                "id"
            );
            assert_eq!(
                CStr::from_ptr(sqlite3_column_name(qstmt, 1)).to_str().unwrap(),
                "name"
            );
            assert!(sqlite3_column_name(qstmt, -1).is_null());
            assert!(sqlite3_column_name(qstmt, 5).is_null());

            // Row 1
            assert_eq!(sqlite3_step(qstmt), SQLITE_ROW);
            assert_eq!(sqlite3_column_type(qstmt, 0), SQLITE_INTEGER);
            assert_eq!(sqlite3_column_int(qstmt, 0), 10);
            assert_eq!(sqlite3_column_int64(qstmt, 0), 10);
            assert_eq!(sqlite3_column_type(qstmt, 1), SQLITE_TEXT);
            let name0_ptr = sqlite3_column_text(qstmt, 1);
            assert!(!name0_ptr.is_null());
            assert_eq!(sqlite3_column_bytes(qstmt, 1), 5);
            assert_eq!(sqlite3_column_type(qstmt, 2), SQLITE_FLOAT);
            assert!((sqlite3_column_double(qstmt, 2) - 98.5).abs() < 1e-9);
            assert_eq!(sqlite3_column_type(qstmt, 3), SQLITE_BLOB);
            let blob_ptr = sqlite3_column_blob(qstmt, 3);
            assert!(!blob_ptr.is_null());
            assert_eq!(sqlite3_column_bytes(qstmt, 3), 4);
            let got_blob = std::slice::from_raw_parts(blob_ptr.cast::<u8>(), 4);
            assert_eq!(got_blob, &blob);
            assert_eq!(sqlite3_column_type(qstmt, 4), SQLITE_NULL);
            assert!(sqlite3_column_text(qstmt, 4).is_null());
            // Verify column 1 text pointer remained valid after inspecting other columns.
            assert_eq!(
                CStr::from_ptr(name0_ptr.cast::<c_char>()).to_str().unwrap(),
                "alpha"
            );

            // Row 2 — also test reading two text columns simultaneously (Stacked Borrows check).
            assert_eq!(sqlite3_step(qstmt), SQLITE_ROW);
            assert_eq!(sqlite3_column_int64(qstmt, 0), 20);
            let p_name = sqlite3_column_text(qstmt, 1);
            let p_note = sqlite3_column_text(qstmt, 4);
            assert_eq!(
                CStr::from_ptr(p_name.cast::<c_char>()).to_str().unwrap(),
                "beta"
            );
            assert_eq!(
                CStr::from_ptr(p_note.cast::<c_char>()).to_str().unwrap(),
                "second row"
            );

            assert_eq!(sqlite3_step(qstmt), SQLITE_DONE);
            assert_eq!(sqlite3_finalize(qstmt), SQLITE_OK);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn miri_exec_callback_abort_and_error_handling() {
        unsafe {
            let mut db: *mut sqlite3 = ptr::null_mut();
            let mem = CString::new(":memory:").unwrap();
            assert_eq!(sqlite3_open(mem.as_ptr(), &mut db), SQLITE_OK);

            let setup = CString::new(
                "CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT NOT NULL); \
                 INSERT INTO t VALUES (1, 'one'); \
                 INSERT INTO t VALUES (2, 'two');",
            )
            .unwrap();
            assert_eq!(
                sqlite3_exec(db, setup.as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                SQLITE_OK
            );

            // Constraint violation sets SQLITE_CONSTRAINT + errmsg freed by sqlite3_free.
            let bad_ins = CString::new("INSERT INTO t VALUES (1, 'dup');").unwrap();
            let mut errmsg: *mut c_char = ptr::null_mut();
            assert_eq!(
                sqlite3_exec(db, bad_ins.as_ptr(), None, ptr::null_mut(), &mut errmsg),
                SQLITE_CONSTRAINT
            );
            assert_eq!(sqlite3_errcode(db), SQLITE_CONSTRAINT);
            assert!(!errmsg.is_null());
            assert!(!CStr::from_ptr(errmsg).to_str().unwrap().is_empty());
            sqlite3_free(errmsg.cast::<c_void>());

            // Callback returning non-zero aborts query with SQLITE_ABORT.
            unsafe extern "C" fn abort_after_first(
                arg: *mut c_void,
                n_cols: c_int,
                vals: *mut *mut c_char,
                cols: *mut *mut c_char,
            ) -> c_int {
                let count = &mut *arg.cast::<i32>();
                *count += 1;
                assert_eq!(n_cols, 2);
                assert_eq!(CStr::from_ptr(*cols).to_str().unwrap(), "id");
                assert_eq!(CStr::from_ptr(*vals).to_str().unwrap(), "1");
                1 // non-zero aborts
            }

            let mut seen = 0i32;
            let q = CString::new("SELECT id, v FROM t ORDER BY id;").unwrap();
            let mut abort_msg: *mut c_char = ptr::null_mut();
            assert_eq!(
                sqlite3_exec(
                    db,
                    q.as_ptr(),
                    Some(abort_after_first),
                    (&mut seen as *mut i32).cast::<c_void>(),
                    &mut abort_msg,
                ),
                SQLITE_ABORT
            );
            assert_eq!(seen, 1);
            assert!(!abort_msg.is_null());
            sqlite3_free(abort_msg.cast::<c_void>());

            // Test sqlite3_close_v2 deferred cleanup when statement is still active.
            let mut s: *mut sqlite3_stmt = ptr::null_mut();
            assert_eq!(
                sqlite3_prepare_v2(db, q.as_ptr(), -1, &mut s, ptr::null_mut()),
                SQLITE_OK
            );
            assert_eq!(sqlite3_close_v2(db), SQLITE_OK);
            assert_eq!(sqlite3_finalize(s), SQLITE_OK);
        }
    }
}
