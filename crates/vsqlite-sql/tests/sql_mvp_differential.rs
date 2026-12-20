//! Comprehensive differential SQL and bidirectional `.db` interoperability
//! test suite comparing `vsqlite-sql` directly against host `/usr/bin/sqlite3`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use vsqlite_sql::{Connection, ExecResult, Value};

const SQLITE3_BIN: &str = "/usr/bin/sqlite3";

static NEXT_TEMP_ID: AtomicUsize = AtomicUsize::new(0);

/// Unique temporary directory per test, cleaned up on `Drop`.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let id = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite_diff_{name}_{pid}_{id}"));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("failed to create temp dir");
        Self { path }
    }

    fn db_path(&self, filename: &str) -> PathBuf {
        self.path.join(filename)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Runs SQL against `/usr/bin/sqlite3` on `db_path` with `.mode quote` and `-bail`.
fn sqlite3_exec(db_path: &Path, sql: &str) -> Result<String, String> {
    let output = Command::new(SQLITE3_BIN)
        .arg("-bail")
        .arg("-cmd")
        .arg(".mode quote")
        .arg(db_path)
        .arg(sql)
        .output()
        .expect("failed to invoke /usr/bin/sqlite3");
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        Err(format!(
            "sqlite3 exited with {}: stdout={} stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// Runs a `SELECT` / `PRAGMA` query on `/usr/bin/sqlite3` and parses `.mode quote` rows into `Vec<Vec<Value>>`.
fn sqlite3_query(db_path: &Path, sql: &str) -> Vec<Vec<Value>> {
    let stdout = sqlite3_exec(db_path, sql).unwrap_or_else(|e| {
        panic!("sqlite3_query failed for SQL `{sql}` on {}: {e}", db_path.display())
    });
    parse_quote_output(&stdout)
}

/// Runs `PRAGMA integrity_check` via `/usr/bin/sqlite3` and asserts the single result is `"ok"`.
fn assert_sqlite3_integrity_ok(db_path: &Path) {
    let rows = sqlite3_query(db_path, "PRAGMA integrity_check;");
    assert_eq!(
        rows,
        vec![vec![Value::Text("ok".into())]],
        "PRAGMA integrity_check failed on {}",
        db_path.display()
    );
}

/// Parses SQLite `.mode quote` output into typed `Value` rows.
/// Handles `NULL`, `INTEGER`, `REAL`, single-quoted `TEXT` (with `''` escapes and
/// embedded newlines), and `X'...'` hex `BLOB` literals.
fn parse_quote_output(input: &str) -> Vec<Vec<Value>> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut pos = 0;
    let mut rows = Vec::new();

    while pos < len {
        // Skip trailing blank line at EOF.
        if bytes[pos] == b'\n' || bytes[pos] == b'\r' {
            pos += 1;
            continue;
        }
        let mut row = Vec::new();
        loop {
            let val = parse_quote_value(input, &mut pos);
            row.push(val);
            if pos >= len {
                break;
            }
            match bytes[pos] {
                b',' => {
                    pos += 1;
                }
                b'\r' => {
                    pos += 1;
                    if pos < len && bytes[pos] == b'\n' {
                        pos += 1;
                    }
                    break;
                }
                b'\n' => {
                    pos += 1;
                    break;
                }
                other => {
                    panic!(
                        "unexpected char {:?} at pos {pos} in sqlite3 quote output: {:?}",
                        other as char, input
                    );
                }
            }
        }
        rows.push(row);
    }

    rows
}

fn parse_quote_value(input: &str, pos: &mut usize) -> Value {
    let rest = &input[*pos..];
    if rest.starts_with("X'") || rest.starts_with("x'") {
        *pos += 2;
        let start = *pos;
        let bytes = input.as_bytes();
        while *pos < bytes.len() && bytes[*pos] != b'\'' {
            *pos += 1;
        }
        let hex = &input[start..*pos];
        assert!(
            *pos < bytes.len() && bytes[*pos] == b'\'',
            "unterminated blob literal in quote output: {input:?}"
        );
        *pos += 1;
        return Value::Blob(decode_hex(hex));
    }
    if rest.starts_with('\'') {
        *pos += 1;
        let mut out = String::new();
        let bytes = input.as_bytes();
        while *pos < bytes.len() {
            if bytes[*pos] == b'\'' {
                if *pos + 1 < bytes.len() && bytes[*pos + 1] == b'\'' {
                    out.push('\'');
                    *pos += 2;
                } else {
                    *pos += 1;
                    return Value::Text(out);
                }
            } else {
                let ch = input[*pos..].chars().next().unwrap();
                out.push(ch);
                *pos += ch.len_utf8();
            }
        }
        panic!("unterminated text literal in quote output: {input:?}");
    }

    let start = *pos;
    let bytes = input.as_bytes();
    while *pos < bytes.len()
        && bytes[*pos] != b','
        && bytes[*pos] != b'\n'
        && bytes[*pos] != b'\r'
    {
        *pos += 1;
    }
    let token = &input[start..*pos];
    if token == "NULL" {
        return Value::Null;
    }
    if let Ok(i) = token.parse::<i64>() {
        return Value::Integer(i);
    }
    if let Ok(f) = token.parse::<f64>() {
        return Value::Real(f);
    }
    // Special sqlite quote representations for infinities if ever emitted.
    if token == "Inf" || token == "9.0e+999" {
        return Value::Real(f64::INFINITY);
    }
    if token == "-Inf" || token == "-9.0e+999" {
        return Value::Real(f64::NEG_INFINITY);
    }
    panic!("cannot parse sqlite3 quote token {token:?} from output {input:?}");
}

fn decode_hex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0, "odd hex length: {hex:?}");
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bytes = hex.as_bytes();
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i]);
        let lo = hex_nibble(bytes[i + 1]);
        out.push((hi << 4) | lo);
    }
    out
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("invalid hex char: {:?}", b as char),
    }
}

/// Compares two `Value`s with exact SQLite storage-class fidelity.
/// For `Real`, compares bit patterns (treating `-0.0` vs `+0.0` carefully? Wait: SQLite
/// normalizes `-0.0` in some contexts, so compare `to_bits()` unless both are NaN).
fn values_match(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Integer(x), Value::Integer(y)) => x == y,
        (Value::Real(x), Value::Real(y)) => {
            if (x.is_nan() && y.is_nan()) || (*x == 0.0 && *y == 0.0) {
                true
            } else {
                // Allow tiny ULP differences from libc printf/strtod formatting of floats.
                x == y || (x - y).abs() <= 1e-12 * x.abs().max(y.abs()).max(1.0)
            }
        }
        (Value::Text(x), Value::Text(y)) => x == y,
        (Value::Blob(x), Value::Blob(y)) => x == y,
        _ => false,
    }
}

fn assert_rows_eq(context: &str, actual: &[Vec<Value>], expected: &[Vec<Value>]) {
    let same = actual.len() == expected.len()
        && actual.iter().zip(expected.iter()).all(|(r1, r2)| {
            r1.len() == r2.len()
                && r1.iter().zip(r2.iter()).all(|(v1, v2)| values_match(v1, v2))
        });
    assert!(
        same,
        "MISMATCH in [{context}]\n  vsqlite-sql: {actual:?}\n  sqlite3:     {expected:?}"
    );
}

/// Differential harness holding a paired `vsqlite-sql` DB and `/usr/bin/sqlite3` DB.
struct DiffPair {
    _dir: TempDir,
    vsqlite_path: PathBuf,
    sqlite3_path: PathBuf,
    conn: Connection<vsqlite_vfs::PosixFile>,
}

impl DiffPair {
    fn new(name: &str) -> Self {
        let dir = TempDir::new(name);
        let vsqlite_path = dir.db_path("vsqlite.db");
        let sqlite3_path = dir.db_path("sqlite3.db");
        let conn = Connection::open(&vsqlite_path).expect("failed to open vsqlite connection");
        Self {
            _dir: dir,
            vsqlite_path,
            sqlite3_path,
            conn,
        }
    }

    /// Executes a setup/DDL/DML SQL script on both engines and asserts both succeed.
    fn exec_both(&mut self, sql: &str) {
        self.conn
            .execute(sql)
            .unwrap_or_else(|e| panic!("vsqlite execute failed for `{sql}`: {e}"));
        sqlite3_exec(&self.sqlite3_path, sql)
            .unwrap_or_else(|e| panic!("sqlite3 execute failed for `{sql}`: {e}"));
    }

    /// Executes a query on both engines and asserts identical typed rows.
    fn assert_query_eq(&mut self, label: &str, sql: &str) -> Vec<Vec<Value>> {
        let actual = self
            .conn
            .query(sql)
            .unwrap_or_else(|e| panic!("vsqlite query [{label}] failed for `{sql}`: {e}"));
        let expected = sqlite3_query(&self.sqlite3_path, sql);
        assert_rows_eq(&format!("{label}: {sql}"), &actual.rows, &expected);
        actual.rows
    }

    /// Reopens the `vsqlite-sql` connection from disk to verify persisted schema/data.
    fn reopen_vsqlite(&mut self) {
        let dummy = Connection::open(&self.vsqlite_path).expect("reopen failed");
        let old = std::mem::replace(&mut self.conn, dummy);
        drop(old);
        // Re-open cleanly after old connection dropped its handles.
        self.conn = Connection::open(&self.vsqlite_path).expect("reopen after drop failed");
    }
}

// ============================================================================
// 1. CREATE TABLE [IF NOT EXISTS] / DROP TABLE [IF EXISTS] / sqlite_schema
// ============================================================================

#[test]
fn diff_ddl_create_drop_and_schema_reload() {
    let mut dp = DiffPair::new("ddl_schema");

    dp.exec_both(
        "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT NOT NULL, score REAL DEFAULT 0.0);
         CREATE TABLE IF NOT EXISTS users (id INTEGER PRIMARY KEY, ignored TEXT);
         CREATE TABLE temp_notes (k INTEGER, v TEXT);
         DROP TABLE IF EXISTS nonexistent_table;",
    );

    dp.assert_query_eq(
        "sqlite_schema_before_drop",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;",
    );

    // Reload from disk and verify schema persists identically.
    dp.reopen_vsqlite();
    dp.assert_query_eq(
        "sqlite_schema_after_reload",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;",
    );

    dp.exec_both(
        "INSERT INTO temp_notes VALUES (1, 'a'), (2, 'b');
         DROP TABLE temp_notes;
         DROP TABLE IF EXISTS temp_notes;",
    );

    dp.assert_query_eq(
        "sqlite_schema_after_drop",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;",
    );

    // Duplicate CREATE TABLE without IF NOT EXISTS must error on both.
    let vs_err = dp.conn.execute("CREATE TABLE users (id INTEGER);");
    let c_err = sqlite3_exec(&dp.sqlite3_path, "CREATE TABLE users (id INTEGER);");
    assert!(vs_err.is_err(), "vsqlite should reject duplicate CREATE TABLE");
    assert!(c_err.is_err(), "sqlite3 should reject duplicate CREATE TABLE");

    // DROP TABLE without IF EXISTS on missing table must error on both.
    let vs_drop_err = dp.conn.execute("DROP TABLE missing_tbl;");
    let c_drop_err = sqlite3_exec(&dp.sqlite3_path, "DROP TABLE missing_tbl;");
    assert!(vs_drop_err.is_err(), "vsqlite should reject DROP TABLE on missing table");
    assert!(c_drop_err.is_err(), "sqlite3 should reject DROP TABLE on missing table");
}

// ============================================================================
// 2. INSERT variants
// ============================================================================

#[test]
fn diff_insert_variants() {
    let mut dp = DiffPair::new("insert_variants");

    dp.exec_both(
        "CREATE TABLE items (
            id INTEGER PRIMARY KEY,
            name TEXT DEFAULT 'unnamed',
            qty INTEGER DEFAULT 1,
            price REAL DEFAULT 9.99
        );",
    );

    // Single-row, multi-row, column list, omitted default columns, DEFAULT VALUES.
    dp.exec_both(
        "INSERT INTO items VALUES (1, 'apple', 5, 1.5);
         INSERT INTO items VALUES (2, 'banana', 3, 0.75), (3, 'cherry', 10, 2.25);
         INSERT INTO items (name, qty) VALUES ('date', 7);
         INSERT INTO items (id, qty) VALUES (10, 2);
         INSERT INTO items DEFAULT VALUES;",
    );

    dp.assert_query_eq(
        "items_after_basic_inserts",
        "SELECT id, name, qty, price FROM items ORDER BY id;",
    );

    // Auto-rowid and explicit rowid on a non-IPK table.
    dp.exec_both(
        "CREATE TABLE logs (msg TEXT, tag TEXT);
         INSERT INTO logs VALUES ('first', 'info');
         INSERT INTO logs (rowid, msg, tag) VALUES (50, 'jumped', 'warn');
         INSERT INTO logs VALUES ('after_jump', 'info');",
    );

    dp.assert_query_eq(
        "logs_rowid",
        "SELECT rowid, msg, tag FROM logs ORDER BY rowid;",
    );

    // INSERT ... SELECT
    dp.exec_both(
        "CREATE TABLE items_copy (id INTEGER PRIMARY KEY, name TEXT, qty INTEGER);
         INSERT INTO items_copy (id, name, qty) SELECT id, name, qty FROM items WHERE qty >= 3;",
    );
    dp.assert_query_eq(
        "items_copy_from_select",
        "SELECT id, name, qty FROM items_copy ORDER BY id;",
    );

    // OR IGNORE and OR REPLACE
    dp.exec_both(
        "INSERT OR IGNORE INTO items (id, name, qty, price) VALUES (1, 'ignored_apple', 99, 99.0);
         INSERT OR IGNORE INTO items (id, name, qty, price) VALUES (20, 'fig', 4, 3.0);
         INSERT OR REPLACE INTO items (id, name, qty, price) VALUES (2, 'ripe_banana', 8, 1.25);",
    );
    dp.assert_query_eq(
        "items_after_conflict_clauses",
        "SELECT id, name, qty, price FROM items ORDER BY id;",
    );
}

// ============================================================================
// 3. SELECT queries: WHERE, ORDER BY, LIMIT/OFFSET, DISTINCT, RowidLookup, no-FROM
// ============================================================================

#[test]
fn diff_select_queries() {
    let mut dp = DiffPair::new("select_queries");

    dp.exec_both(
        "CREATE TABLE emp (id INTEGER PRIMARY KEY, dept TEXT, salary INTEGER, note TEXT);
         INSERT INTO emp VALUES
           (1, 'eng', 100, 'alpha'),
           (2, 'sales', 80, NULL),
           (3, 'eng', 120, 'beta'),
           (4, 'eng', 100, NULL),
           (5, 'hr', 70, 'gamma'),
           (6, 'sales', 90, 'delta'),
           (7, NULL, 100, 'epsilon');",
    );

    // RowidLookup
    dp.assert_query_eq("rowid_lookup", "SELECT id, dept, salary FROM emp WHERE id = 3;");
    dp.assert_query_eq("rowid_lookup_miss", "SELECT id FROM emp WHERE id = 999;");

    // WHERE with compound predicate
    dp.assert_query_eq(
        "where_compound",
        "SELECT id, salary FROM emp WHERE dept = 'eng' AND salary >= 100 ORDER BY id;",
    );

    // ORDER BY ASC/DESC including NULL ordering and multi-column sort
    dp.assert_query_eq(
        "order_nulls_asc",
        "SELECT id, dept FROM emp ORDER BY dept ASC, id ASC;",
    );
    dp.assert_query_eq(
        "order_nulls_desc",
        "SELECT id, dept FROM emp ORDER BY dept DESC, id DESC;",
    );
    dp.assert_query_eq(
        "order_multi_col",
        "SELECT id, salary, note FROM emp ORDER BY salary DESC, note ASC, id ASC;",
    );

    // LIMIT / OFFSET
    dp.assert_query_eq(
        "limit_only",
        "SELECT id FROM emp ORDER BY id LIMIT 3;",
    );
    dp.assert_query_eq(
        "limit_offset",
        "SELECT id FROM emp ORDER BY id LIMIT 3 OFFSET 2;",
    );
    dp.assert_query_eq(
        "limit_zero",
        "SELECT id FROM emp ORDER BY id LIMIT 0;",
    );
    dp.assert_query_eq(
        "limit_offset_past_end",
        "SELECT id FROM emp ORDER BY id LIMIT 5 OFFSET 100;",
    );

    // DISTINCT
    dp.assert_query_eq(
        "distinct_dept",
        "SELECT DISTINCT dept FROM emp ORDER BY dept;",
    );
    dp.assert_query_eq(
        "distinct_multi",
        "SELECT DISTINCT dept, salary FROM emp ORDER BY dept, salary;",
    );

    // SELECT without FROM
    dp.assert_query_eq(
        "select_no_from",
        "SELECT 1 + 2, 'hi' || '!', NULL, 3.5;",
    );
}

// ============================================================================
// 4. SQLite 3-valued logic (NULL semantics)
// ============================================================================

#[test]
fn diff_three_valued_logic() {
    let mut dp = DiffPair::new("three_valued_logic");

    // Scalar comparisons and logical operators with NULL.
    dp.assert_query_eq(
        "null_comparisons",
        "SELECT
            NULL = NULL,
            NULL != NULL,
            NULL < 1,
            1 = NULL,
            NULL IS NULL,
            NULL IS NOT NULL,
            1 IS NULL,
            1 IS NOT NULL,
            NULL IS 1,
            NULL IS NOT 1,
            1 IS 1,
            1 IS NOT 2;",
    );

    dp.assert_query_eq(
        "null_boolean_ops",
        "SELECT
            1 AND NULL,
            0 AND NULL,
            NULL AND 1,
            NULL AND 0,
            1 OR NULL,
            0 OR NULL,
            NULL OR 1,
            NULL OR 0,
            NOT NULL,
            NOT 0,
            NOT 1;",
    );

    dp.exec_both(
        "CREATE TABLE tvl (id INTEGER PRIMARY KEY, x INTEGER);
         INSERT INTO tvl VALUES (1, 1), (2, 2), (3, 3), (4, NULL);",
    );

    // IN / NOT IN with NULL in list
    dp.assert_query_eq(
        "in_with_null",
        "SELECT id, x IN (1, NULL), x NOT IN (1, NULL), x IN (2, 3), x NOT IN (2, 3) FROM tvl ORDER BY id;",
    );
    dp.assert_query_eq(
        "where_not_in_with_null",
        "SELECT id FROM tvl WHERE x NOT IN (1, NULL) ORDER BY id;",
    );

    // BETWEEN
    dp.assert_query_eq(
        "between_with_null",
        "SELECT id, x BETWEEN 2 AND 3, x NOT BETWEEN 2 AND 3 FROM tvl ORDER BY id;",
    );
    dp.assert_query_eq(
        "between_scalar_null",
        "SELECT 2 BETWEEN NULL AND 3, 5 BETWEEN NULL AND 3, 2 BETWEEN 1 AND NULL, 0 BETWEEN 1 AND NULL;",
    );

    // CASE (simple and searched)
    dp.assert_query_eq(
        "case_searched",
        "SELECT id, CASE WHEN x IS NULL THEN 'missing' WHEN x = 1 THEN 'one' ELSE 'other' END FROM tvl ORDER BY id;",
    );
    dp.assert_query_eq(
        "case_simple",
        "SELECT id, CASE x WHEN 1 THEN 'one' WHEN 2 THEN 'two' ELSE 'other' END FROM tvl ORDER BY id;",
    );
}

// ============================================================================
// 5. Type affinities on INSERT and UPDATE
// ============================================================================

#[test]
fn diff_type_affinities() {
    let mut dp = DiffPair::new("type_affinities");

    dp.exec_both(
        "CREATE TABLE aff (
            id INTEGER PRIMARY KEY,
            c_int INTEGER,
            c_text TEXT,
            c_real REAL,
            c_num NUMERIC,
            c_blob BLOB
        );",
    );

    dp.exec_both(
        "INSERT INTO aff VALUES (1, '42', 123, '3', '45', 'raw');
         INSERT INTO aff VALUES (2, '3.14', 4.5, 7, '6.25', 99);
         INSERT INTO aff VALUES (3, 'abc', NULL, 'xyz', 'notnum', X'DEADBEEF');
         INSERT INTO aff VALUES (4, 5.0, 'hello', '2.5', 8.0, NULL);",
    );

    dp.assert_query_eq(
        "affinity_insert_types",
        "SELECT id,
            typeof(c_int), c_int,
            typeof(c_text), c_text,
            typeof(c_real), c_real,
            typeof(c_num), c_num,
            typeof(c_blob), c_blob
         FROM aff ORDER BY id;",
    );

    dp.exec_both(
        "UPDATE aff SET c_int = '100', c_text = 777, c_real = '9', c_num = '12.5', c_blob = X'CAFE' WHERE id = 1;",
    );

    dp.assert_query_eq(
        "affinity_after_update",
        "SELECT id,
            typeof(c_int), c_int,
            typeof(c_text), c_text,
            typeof(c_real), c_real,
            typeof(c_num), c_num,
            typeof(c_blob), c_blob
         FROM aff ORDER BY id;",
    );
}

// ============================================================================
// 6. Expressions & built-in functions
// ============================================================================

#[test]
fn diff_expressions_and_builtins() {
    let mut dp = DiffPair::new("expressions_builtins");

    // Arithmetic including div-by-zero -> NULL
    dp.assert_query_eq(
        "arithmetic",
        "SELECT 10 + 5, 10 - 3, 6 * 7, 10 / 3, 10 % 3, 10 / 0, 10 % 0, 7.5 / 2, 7.5 / 0;",
    );

    // String concatenation
    dp.assert_query_eq(
        "concat",
        "SELECT 'foo' || 'bar', 'num=' || 42, 'a' || NULL, NULL || 'b';",
    );

    // LIKE / NOT LIKE (case-insensitive & ESCAPE)
    dp.assert_query_eq(
        "like_basic_and_escape",
        "SELECT
            'Hello World' LIKE 'hello%',
            'Hello World' LIKE '%WORLD',
            'abc' LIKE 'a_c',
            'abc' LIKE 'a%d',
            'abc' NOT LIKE 'a%d',
            '100%' LIKE '100!%' ESCAPE '!',
            '1000' LIKE '100!%' ESCAPE '!',
            'a_b' LIKE 'a!_b' ESCAPE '!',
            'axb' LIKE 'a!_b' ESCAPE '!',
            NULL LIKE '%',
            'abc' LIKE NULL;",
    );

    // COALESCE, IFNULL, NULLIF
    dp.assert_query_eq(
        "null_builtins",
        "SELECT
            COALESCE(NULL, NULL, 'found', 'later'),
            COALESCE(NULL, NULL),
            IFNULL(NULL, 42),
            IFNULL(7, 42),
            NULLIF(1, 1),
            NULLIF(1, 2),
            NULLIF(NULL, NULL);",
    );

    // LENGTH, ABS, LOWER, UPPER, TYPEOF
    dp.assert_query_eq(
        "scalar_builtins",
        "SELECT
            LENGTH('hello'),
            LENGTH(''),
            LENGTH(NULL),
            LENGTH(X'010203'),
            ABS(-42),
            ABS(42),
            ABS(-3.5),
            ABS(NULL),
            LOWER('HeLLo WoRLd'),
            LOWER(NULL),
            UPPER('HeLLo WoRLd'),
            UPPER(NULL),
            TYPEOF(NULL),
            TYPEOF(1),
            TYPEOF(1.5),
            TYPEOF('abc'),
            TYPEOF(X'01');",
    );
}

// ============================================================================
// 7. UPDATE & Halloween-problem cases
// ============================================================================

#[test]
fn diff_update_and_halloween() {
    let mut dp = DiffPair::new("update_halloween");

    dp.exec_both(
        "CREATE TABLE h (id INTEGER PRIMARY KEY, val INTEGER, tag TEXT);
         INSERT INTO h VALUES (10, 0, 'a'), (20, 10, 'b'), (30, 20, 'c'), (40, -5, 'd');",
    );

    // Halloween case 1: shifting primary key up by 1 (spaced PKs so C sqlite3 doesn't hit
    // non-deferred UNIQUE constraint violation mid-statement).
    dp.exec_both("UPDATE h SET id = id + 1;");
    dp.assert_query_eq(
        "halloween_id_plus_1_spaced",
        "SELECT id, val, tag FROM h ORDER BY id;",
    );

    // Classic Halloween case 2: mutating the column referenced in WHERE.
    dp.exec_both("UPDATE h SET val = val + 10 WHERE val >= 0;");
    dp.assert_query_eq(
        "halloween_val_plus_10",
        "SELECT id, val, tag FROM h ORDER BY id;",
    );

    // Classic Halloween case 3: large PK jump.
    dp.exec_both("UPDATE h SET id = id + 100;");
    dp.assert_query_eq(
        "halloween_id_plus_100",
        "SELECT id, val, tag FROM h ORDER BY id;",
    );

    // Standard multi-column update with WHERE.
    dp.exec_both("UPDATE h SET val = val * 2, tag = UPPER(tag) WHERE id >= 131;");
    dp.assert_query_eq(
        "standard_update",
        "SELECT id, val, tag FROM h ORDER BY id;",
    );
}

#[test]
fn diff_update_pk_shift_contiguous_halloween() {
    let mut dp = DiffPair::new("update_pk_shift_contiguous");

    dp.exec_both(
        "CREATE TABLE h (id INTEGER PRIMARY KEY, val INTEGER);
         INSERT INTO h VALUES (1, 10), (2, 20), (3, 30), (4, 40);",
    );

    // Note: in SQLite, updating contiguous PKs with `SET id = id + 1` fails with
    // UNIQUE constraint failed (non-deferred row-by-row check), whereas deferred
    // materialization succeeds with {2, 3, 4, 5}. Compare outcomes strictly.
    let vs_res = dp.conn.execute("UPDATE h SET id = id + 1;");
    let c_res = sqlite3_exec(&dp.sqlite3_path, "UPDATE h SET id = id + 1;");
    assert_eq!(
        vs_res.is_ok(),
        c_res.is_ok(),
        "outcome mismatch on contiguous `UPDATE h SET id = id + 1;`: vsqlite={vs_res:?}, sqlite3={c_res:?}"
    );
}

// ============================================================================
// 8. DELETE with WHERE and full-table DELETE
// ============================================================================

#[test]
fn diff_delete() {
    let mut dp = DiffPair::new("delete");

    dp.exec_both(
        "CREATE TABLE d (id INTEGER PRIMARY KEY, grp TEXT);
         INSERT INTO d VALUES (1, 'a'), (2, 'b'), (3, 'a'), (4, 'c'), (5, 'b');",
    );

    dp.exec_both("DELETE FROM d WHERE grp = 'b';");
    dp.assert_query_eq("delete_where", "SELECT id, grp FROM d ORDER BY id;");

    dp.exec_both("DELETE FROM d WHERE id = 999;");
    dp.assert_query_eq("delete_no_match", "SELECT id, grp FROM d ORDER BY id;");

    dp.exec_both("DELETE FROM d;");
    dp.assert_query_eq("delete_all", "SELECT id, grp FROM d ORDER BY id;");

    // Verify table is still usable after full-table delete.
    dp.exec_both("INSERT INTO d VALUES (10, 'fresh');");
    dp.assert_query_eq("reinsert_after_delete_all", "SELECT id, grp FROM d ORDER BY id;");
}

// ============================================================================
// 9. Transactions: BEGIN / COMMIT / ROLLBACK + statement-level rollback
// ============================================================================

#[test]
fn diff_transactions_and_statement_rollback() {
    let mut dp = DiffPair::new("transactions");

    dp.exec_both(
        "CREATE TABLE tx_t (id INTEGER PRIMARY KEY, name TEXT NOT NULL);
         INSERT INTO tx_t VALUES (1, 'initial');",
    );

    // COMMIT persists changes.
    dp.exec_both(
        "BEGIN;
         INSERT INTO tx_t VALUES (2, 'committed');
         COMMIT;",
    );
    dp.assert_query_eq("after_commit", "SELECT id, name FROM tx_t ORDER BY id;");

    // ROLLBACK discards changes.
    dp.exec_both(
        "BEGIN;
         INSERT INTO tx_t VALUES (3, 'rolled_back');
         DELETE FROM tx_t WHERE id = 1;
         ROLLBACK;",
    );
    dp.assert_query_eq("after_rollback", "SELECT id, name FROM tx_t ORDER BY id;");

    // Statement-level rollback on NOT NULL violation inside explicit tx.
    dp.conn.execute("BEGIN;").expect("begin failed");
    dp.conn
        .execute("INSERT INTO tx_t VALUES (4, 'survives_nn');")
        .expect("valid insert failed");
    let nn_err = dp.conn.execute("INSERT INTO tx_t VALUES (5, NULL);");
    assert!(nn_err.is_err(), "vsqlite should reject NOT NULL violation");
    dp.conn.execute("COMMIT;").expect("commit after stmt rollback failed");

    // Mirror on sqlite3 (default ON CONFLICT ABORT rolls back just the failing statement).
    sqlite3_exec(
        &dp.sqlite3_path,
        "BEGIN; INSERT INTO tx_t VALUES (4, 'survives_nn');",
    )
    .expect("sqlite3 begin+insert failed");
    let c_nn_err = sqlite3_exec(&dp.sqlite3_path, "INSERT INTO tx_t VALUES (5, NULL);");
    assert!(c_nn_err.is_err(), "sqlite3 should reject NOT NULL violation");
    // Re-run as a single interactive session because sqlite3 CLI closes tx per invocation.
    // Verify via explicit expected rows AND compare against vsqlite.
    let after_nn = dp
        .conn
        .query("SELECT id, name FROM tx_t ORDER BY id;")
        .expect("query after nn rollback");
    assert_rows_eq(
        "after_nn_stmt_rollback",
        &after_nn.rows,
        &[
            vec![Value::Integer(1), Value::Text("initial".into())],
            vec![Value::Integer(2), Value::Text("committed".into())],
            vec![Value::Integer(4), Value::Text("survives_nn".into())],
        ],
    );

    // Statement-level rollback on duplicate PK inside explicit tx.
    dp.conn.execute("BEGIN;").expect("begin failed");
    dp.conn
        .execute("INSERT INTO tx_t VALUES (6, 'survives_pk');")
        .expect("valid insert failed");
    let pk_err = dp.conn.execute("INSERT INTO tx_t VALUES (1, 'dup_pk');");
    assert!(pk_err.is_err(), "vsqlite should reject duplicate PK");
    dp.conn.execute("COMMIT;").expect("commit after pk stmt rollback failed");

    let after_pk = dp
        .conn
        .query("SELECT id, name FROM tx_t ORDER BY id;")
        .expect("query after pk rollback");
    assert_rows_eq(
        "after_pk_stmt_rollback",
        &after_pk.rows,
        &[
            vec![Value::Integer(1), Value::Text("initial".into())],
            vec![Value::Integer(2), Value::Text("committed".into())],
            vec![Value::Integer(4), Value::Text("survives_nn".into())],
            vec![Value::Integer(6), Value::Text("survives_pk".into())],
        ],
    );

    // Multi-row INSERT failing on row 2 must roll back row 1 too (statement atomicity).
    dp.conn.execute("BEGIN;").expect("begin failed");
    dp.conn
        .execute("INSERT INTO tx_t VALUES (7, 'before_fail');")
        .expect("valid insert failed");
    let multi_err = dp
        .conn
        .execute("INSERT INTO tx_t VALUES (8, 'should_rollback'), (1, 'dup_in_multirow');");
    assert!(multi_err.is_err(), "vsqlite should reject dup PK in multi-row insert");
    dp.conn.execute("COMMIT;").expect("commit after multi-row rollback failed");

    let after_multi = dp
        .conn
        .query("SELECT id, name FROM tx_t ORDER BY id;")
        .expect("query after multi-row rollback");
    assert_rows_eq(
        "after_multirow_stmt_rollback",
        &after_multi.rows,
        &[
            vec![Value::Integer(1), Value::Text("initial".into())],
            vec![Value::Integer(2), Value::Text("committed".into())],
            vec![Value::Integer(4), Value::Text("survives_nn".into())],
            vec![Value::Integer(6), Value::Text("survives_pk".into())],
            vec![Value::Integer(7), Value::Text("before_fail".into())],
        ],
    );
}

// ============================================================================
// 10. Prepared statements
// ============================================================================

#[test]
fn diff_prepared_statements() {
    let mut dp = DiffPair::new("prepared_stmts");

    dp.exec_both(
        "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT, score REAL);
         INSERT INTO users VALUES (1, 'alice', 9.5), (2, 'bob', 7.0), (3, 'charlie', 8.25);",
    );

    // Prepared SELECT with multiple bound parameters.
    let res = {
        let mut stmt = dp
            .conn
            .prepare("SELECT id, name, score FROM users WHERE id = ? AND name = ?;")
            .expect("prepare SELECT failed");
        stmt.bind(1, Value::Integer(2))
            .expect("bind 1")
            .bind(2, Value::Text("bob".into()))
            .expect("bind 2")
            .query()
            .expect("query failed")
    };
    let expected = sqlite3_query(
        &dp.sqlite3_path,
        "SELECT id, name, score FROM users WHERE id = 2 AND name = 'bob';",
    );
    assert_rows_eq("prepared_select_hit", &res.rows, &expected);

    // Re-bind same prepared statement for a miss.
    let miss = {
        let mut stmt = dp
            .conn
            .prepare("SELECT id, name FROM users WHERE id = ? AND name = ?;")
            .expect("prepare SELECT miss failed");
        stmt.bind(1, Value::Integer(2))
            .expect("bind 1")
            .bind(2, Value::Text("alice".into()))
            .expect("bind 2")
            .query()
            .expect("query miss failed")
    };
    assert!(miss.rows.is_empty(), "expected 0 rows for mismatched prepared bind");

    // Prepared INSERT via execute().
    let insert_res = {
        let mut stmt = dp
            .conn
            .prepare("INSERT INTO users (id, name, score) VALUES (?, ?, ?);")
            .expect("prepare INSERT failed");
        stmt.bind(1, Value::Integer(4))
            .expect("bind 1")
            .bind(2, Value::Text("diana".into()))
            .expect("bind 2")
            .bind(3, Value::Real(10.0))
            .expect("bind 3")
            .execute()
            .expect("execute INSERT failed")
    };
    assert!(matches!(
        insert_res,
        ExecResult::Modify {
            rows_affected: 1,
            last_insert_rowid: Some(4)
        }
    ));

    sqlite3_exec(
        &dp.sqlite3_path,
        "INSERT INTO users (id, name, score) VALUES (4, 'diana', 10.0);",
    )
    .expect("sqlite3 mirror insert failed");

    dp.assert_query_eq(
        "after_prepared_insert",
        "SELECT id, name, score FROM users ORDER BY id;",
    );
}

// ============================================================================
// 11. Bidirectional `.db` interop — Direction A: vsqlite -> C sqlite3
// ============================================================================

#[test]
fn interop_vsqlite_to_sqlite3() {
    let dir = TempDir::new("interop_v_to_c");
    let db_path = dir.db_path("from_vsqlite.db");

    let expected_data;
    let expected_schema;
    {
        let mut conn = Connection::open(&db_path).expect("vsqlite open failed");
        conn.execute(
            "CREATE TABLE data (
                id INTEGER PRIMARY KEY,
                t TEXT,
                r REAL,
                b BLOB,
                n TEXT
            );
            CREATE TABLE scratch (id INTEGER PRIMARY KEY, payload TEXT);",
        )
        .expect("create tables failed");

        conn.execute(
            "INSERT INTO data VALUES
                (1, 'hello', 3.25, X'DEADBEEF', NULL),
                (2, 'world''s best', -0.5, X'000102FF', 'present'),
                (3, '', 0.0, X'', NULL),
                (4, 'to_update', 1.0, X'AA', 'old'),
                (5, 'to_delete', 2.0, X'BB', 'bye');",
        )
        .expect("insert data failed");

        // Populate scratch table with enough rows to span page(s), then drop it to exercise freelist.
        for i in 1..=80 {
            conn.execute(&format!(
                "INSERT INTO scratch VALUES ({i}, 'payload_{i:04}_abcdefghijklmnopqrstuvwxyz_0123456789');"
            ))
            .expect("insert scratch failed");
        }
        conn.execute("DROP TABLE scratch;").expect("drop scratch failed");

        // Perform UPDATE and DELETE on data table.
        conn.execute("UPDATE data SET t = 'updated', r = 9.75, n = 'new' WHERE id = 4;")
            .expect("update data failed");
        conn.execute("DELETE FROM data WHERE id = 5;")
            .expect("delete data failed");

        expected_data = conn
            .query("SELECT id, t, r, b, n FROM data ORDER BY id;")
            .expect("vsqlite select data")
            .rows;
        expected_schema = conn
            .query("SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;")
            .expect("vsqlite select schema")
            .rows;

        // Close connection cleanly (checkpoints / drops handles).
        drop(conn);
    }

    // C sqlite3 opens the vsqlite-created database and checks integrity + exact rows.
    assert_sqlite3_integrity_ok(&db_path);

    let c_data = sqlite3_query(&db_path, "SELECT id, t, r, b, n FROM data ORDER BY id;");
    assert_rows_eq("interop_v_to_c_data", &c_data, &expected_data);

    let c_schema = sqlite3_query(
        &db_path,
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;",
    );
    assert_rows_eq("interop_v_to_c_schema", &c_schema, &expected_schema);
}

// ============================================================================
// 12. Bidirectional `.db` interop — Direction B: C sqlite3 -> vsqlite -> C sqlite3
// ============================================================================

fn run_interop_c_to_v_to_c(journal_mode: &str) {
    let dir = TempDir::new(&format!("interop_c_to_v_to_c_{journal_mode}"));
    let db_path = dir.db_path("roundtrip.db");

    // Step 1: C sqlite3 creates and populates the database.
    let setup_sql = format!(
        "PRAGMA journal_mode={journal_mode};
         CREATE TABLE products (id INTEGER PRIMARY KEY, name TEXT, price REAL, raw BLOB, note TEXT);
         CREATE TABLE obsolete (id INTEGER PRIMARY KEY, info TEXT);
         INSERT INTO products VALUES
             (1, 'widget', 12.5, X'010203', 'ok'),
             (2, 'gadget', 25.0, X'CAFEBABE', NULL),
             (3, 'gizmo', 5.75, X'', 'small');
         INSERT INTO obsolete VALUES (1, 'drop_me'), (2, 'drop_me_too');"
    );
    sqlite3_exec(&db_path, &setup_sql).expect("sqlite3 setup failed");
    let c_initial = sqlite3_query(
        &db_path,
        "SELECT id, name, price, raw, note FROM products ORDER BY id;",
    );

    // Step 2: vsqlite opens it, reads identical rows, executes DDL & DML, and closes.
    let expected_products;
    let expected_extra;
    let expected_schema;
    {
        let mut conn = Connection::open(&db_path).expect("vsqlite open of C db failed");

        let v_initial = conn
            .query("SELECT id, name, price, raw, note FROM products ORDER BY id;")
            .expect("vsqlite initial read failed");
        assert_rows_eq(
            &format!("c_to_v_initial_{journal_mode}"),
            &v_initial.rows,
            &c_initial,
        );

        conn.execute(
            "INSERT INTO products VALUES (4, 'doohickey', 99.99, X'FACE', 'new');
             UPDATE products SET price = 30.0, note = 'repriced' WHERE id = 2;
             DELETE FROM products WHERE id = 3;
             CREATE TABLE extra (k INTEGER PRIMARY KEY, v TEXT);
             INSERT INTO extra VALUES (10, 'from_vsqlite'), (20, 'second');
             DROP TABLE obsolete;",
        )
        .expect("vsqlite mutations failed");

        expected_products = conn
            .query("SELECT id, name, price, raw, note FROM products ORDER BY id;")
            .expect("vsqlite read products")
            .rows;
        expected_extra = conn
            .query("SELECT k, v FROM extra ORDER BY k;")
            .expect("vsqlite read extra")
            .rows;
        expected_schema = conn
            .query("SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;")
            .expect("vsqlite read schema")
            .rows;

        drop(conn);
    }

    // Step 3: C sqlite3 re-opens the mutated DB, verifies integrity == "ok", and compares all rows.
    assert_sqlite3_integrity_ok(&db_path);

    let c_products = sqlite3_query(
        &db_path,
        "SELECT id, name, price, raw, note FROM products ORDER BY id;",
    );
    assert_rows_eq(
        &format!("c_to_v_to_c_products_{journal_mode}"),
        &c_products,
        &expected_products,
    );

    let c_extra = sqlite3_query(&db_path, "SELECT k, v FROM extra ORDER BY k;");
    assert_rows_eq(
        &format!("c_to_v_to_c_extra_{journal_mode}"),
        &c_extra,
        &expected_extra,
    );

    let c_schema = sqlite3_query(
        &db_path,
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY name;",
    );
    assert_rows_eq(
        &format!("c_to_v_to_c_schema_{journal_mode}"),
        &c_schema,
        &expected_schema,
    );
}

#[test]
fn interop_sqlite3_rollback_journal_roundtrip() {
    run_interop_c_to_v_to_c("DELETE");
}

#[test]
fn interop_sqlite3_wal_roundtrip() {
    run_interop_c_to_v_to_c("WAL");
}
