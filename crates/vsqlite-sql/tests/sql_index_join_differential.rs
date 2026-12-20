//! Comprehensive differential SQL and bidirectional `.db` interoperability
//! test suite for secondary indexes, `UNIQUE` constraints, multi-table joins,
//! and subqueries, comparing `vsqlite-sql` against host `/usr/bin/sqlite3`
//! and (for index tests) against an unindexed full-scan shadow table.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use vsqlite_sql::{Connection, Value};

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
        let path = std::env::temp_dir().join(format!("vsqlite_idxjoin_{name}_{pid}_{id}"));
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

/// Runs a `SELECT` / `PRAGMA` query on `/usr/bin/sqlite3` and parses `.mode quote` rows.
fn sqlite3_query(db_path: &Path, sql: &str) -> Vec<Vec<Value>> {
    let stdout = sqlite3_exec(db_path, sql).unwrap_or_else(|e| {
        panic!(
            "sqlite3_query failed for SQL `{sql}` on {}: {e}",
            db_path.display()
        )
    });
    parse_quote_output(&stdout)
}

/// Runs `PRAGMA integrity_check` via `/usr/bin/sqlite3` and asserts the single result is `"ok"`.
fn assert_sqlite3_integrity_ok(db_path: &Path) {
    let rows = sqlite3_query(db_path, "PRAGMA integrity_check;");
    assert_eq!(
        rows,
        vec![vec![Value::Text("ok".into())]],
        "C sqlite3 PRAGMA integrity_check failed on {}",
        db_path.display()
    );
}

/// Runs `PRAGMA integrity_check` via `vsqlite-sql` and asserts the single result is `"ok"`.
fn assert_vsqlite_integrity_ok(conn: &mut Connection<vsqlite_vfs::PosixFile>, context: &str) {
    let res = conn
        .query("PRAGMA integrity_check;")
        .unwrap_or_else(|e| panic!("vsqlite PRAGMA integrity_check failed [{context}]: {e}"));
    assert_eq!(
        res.rows,
        vec![vec![Value::Text("ok".into())]],
        "vsqlite PRAGMA integrity_check failed [{context}]: {:?}",
        res.rows
    );
}

/// Parses SQLite `.mode quote` output into typed `Value` rows.
fn parse_quote_output(input: &str) -> Vec<Vec<Value>> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut pos = 0;
    let mut rows = Vec::new();

    while pos < len {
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

fn values_match(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Integer(x), Value::Integer(y)) => x == y,
        (Value::Real(x), Value::Real(y)) => {
            if (x.is_nan() && y.is_nan()) || (*x == 0.0 && *y == 0.0) {
                true
            } else {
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
        "MISMATCH in [{context}]\n  actual:   {actual:?}\n  expected: {expected:?}"
    );
}

/// Runs `EXPLAIN QUERY PLAN <sql>` on `vsqlite-sql` and joins all detail columns.
fn explain_detail(conn: &mut Connection<vsqlite_vfs::PosixFile>, sql: &str) -> String {
    let explain_sql = format!("EXPLAIN QUERY PLAN {sql}");
    let res = conn
        .query(&explain_sql)
        .unwrap_or_else(|e| panic!("EXPLAIN QUERY PLAN failed for `{sql}`: {e}"));
    res.rows
        .iter()
        .filter_map(|row| match row.last() {
            Some(Value::Text(s)) => Some(s.as_str()),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("\n")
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

    fn exec_both(&mut self, sql: &str) {
        self.conn
            .execute(sql)
            .unwrap_or_else(|e| panic!("vsqlite execute failed for `{sql}`: {e}"));
        sqlite3_exec(&self.sqlite3_path, sql)
            .unwrap_or_else(|e| panic!("sqlite3 execute failed for `{sql}`: {e}"));
    }

    fn exec_both_err(&mut self, label: &str, sql: &str) {
        let vs = self.conn.execute(sql);
        let cs = sqlite3_exec(&self.sqlite3_path, sql);
        assert!(
            vs.is_err(),
            "[{label}] vsqlite unexpectedly succeeded for `{sql}`"
        );
        assert!(
            cs.is_err(),
            "[{label}] sqlite3 unexpectedly succeeded for `{sql}`"
        );
    }

    fn assert_query_eq(&mut self, label: &str, sql: &str) -> Vec<Vec<Value>> {
        let actual = self
            .conn
            .query(sql)
            .unwrap_or_else(|e| panic!("vsqlite query [{label}] failed for `{sql}`: {e}"));
        let expected = sqlite3_query(&self.sqlite3_path, sql);
        assert_rows_eq(&format!("{label}: {sql}"), &actual.rows, &expected);
        actual.rows
    }

    /// Asserts that `sql` on indexed table `indexed_tbl` matches:
    /// 1. the same query on `/usr/bin/sqlite3`, AND
    /// 2. the same query rewritten against unindexed shadow table `shadow_tbl` on `vsqlite-sql`.
    fn assert_indexed_and_shadow_eq(
        &mut self,
        label: &str,
        sql_indexed: &str,
        sql_shadow: &str,
    ) {
        let indexed_rows = self.assert_query_eq(label, sql_indexed);
        let shadow_rows = self
            .conn
            .query(sql_shadow)
            .unwrap_or_else(|e| panic!("vsqlite shadow query [{label}] failed for `{sql_shadow}`: {e}"))
            .rows;
        assert_rows_eq(
            &format!("{label} (indexed vs shadow): {sql_indexed}"),
            &indexed_rows,
            &shadow_rows,
        );
    }

    fn reopen_vsqlite(&mut self) {
        let dummy = Connection::open(&self.vsqlite_path).expect("reopen failed");
        let old = std::mem::replace(&mut self.conn, dummy);
        drop(old);
        self.conn = Connection::open(&self.vsqlite_path).expect("reopen after drop failed");
    }
}

// ============================================================================
// 1. Secondary Index DDL & EXPLAIN QUERY PLAN
// ============================================================================

#[test]
fn diff_index_ddl_lifecycle_and_explain_plan() {
    let mut dp = DiffPair::new("index_ddl_eqp");

    dp.exec_both(
        "CREATE TABLE items (
            id INTEGER PRIMARY KEY,
            cat TEXT,
            code INTEGER,
            price REAL,
            note TEXT
        );
        INSERT INTO items VALUES
            (1, 'book',  10, 12.5, 'a'),
            (2, 'book',  20, 19.0, 'b'),
            (3, 'game',  10, 49.9, 'c'),
            (4, 'game',  30, 59.9, NULL),
            (5, 'music', 20, 9.99, 'd');",
    );

    // Backfill indexes on already-populated table.
    dp.exec_both(
        "CREATE INDEX idx_items_code ON items (code);
         CREATE INDEX IF NOT EXISTS idx_items_code ON items (code);
         CREATE INDEX idx_items_cat_code ON items (cat, code);
         CREATE UNIQUE INDEX idx_items_unique_note ON items (note);
         DROP INDEX IF EXISTS idx_does_not_exist;",
    );

    // Duplicate index name errors (and colliding with table name).
    dp.exec_both_err(
        "duplicate_index_name",
        "CREATE INDEX idx_items_code ON items (price);",
    );
    dp.exec_both_err(
        "index_collides_with_table",
        "CREATE INDEX items ON items (price);",
    );
    dp.exec_both_err(
        "drop_missing_index",
        "DROP INDEX idx_does_not_exist;",
    );

    dp.assert_query_eq(
        "sqlite_schema_with_indexes",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );

    // EXPLAIN QUERY PLAN: single-column equality and range predicates use idx_items_code.
    for sql in [
        "SELECT id FROM items WHERE code = 10;",
        "SELECT id FROM items WHERE code < 20;",
        "SELECT id FROM items WHERE code <= 20;",
        "SELECT id FROM items WHERE code > 10;",
        "SELECT id FROM items WHERE code >= 20;",
        "SELECT id FROM items WHERE code BETWEEN 10 AND 20;",
    ] {
        let plan = explain_detail(&mut dp.conn, sql);
        assert!(
            plan.contains("USING INDEX idx_items_code"),
            "expected USING INDEX idx_items_code for `{sql}`, got:\n{plan}"
        );
    }

    // Leading composite prefix uses idx_items_cat_code.
    for sql in [
        "SELECT id FROM items WHERE cat = 'book';",
        "SELECT id FROM items WHERE cat = 'book' AND code = 20;",
        "SELECT id FROM items WHERE cat = 'game' AND code >= 10;",
    ] {
        let plan = explain_detail(&mut dp.conn, sql);
        assert!(
            plan.contains("USING INDEX idx_items_cat_code"),
            "expected USING INDEX idx_items_cat_code for `{sql}`, got:\n{plan}"
        );
    }

    // Unindexed column falls back to full SCAN.
    let scan_plan = explain_detail(&mut dp.conn, "SELECT id FROM items WHERE price = 12.5;");
    assert!(
        scan_plan.contains("SCAN items") && !scan_plan.contains("USING INDEX"),
        "expected plain SCAN items for unindexed predicate, got:\n{scan_plan}"
    );

    // Reopen and verify indexes persist and planner still picks them.
    dp.reopen_vsqlite();
    dp.assert_query_eq(
        "sqlite_schema_after_reopen",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );
    let plan_after = explain_detail(&mut dp.conn, "SELECT id FROM items WHERE code = 20;");
    assert!(
        plan_after.contains("USING INDEX idx_items_code"),
        "expected USING INDEX idx_items_code after reopen, got:\n{plan_after}"
    );
    dp.assert_query_eq(
        "lookup_after_reopen",
        "SELECT id, cat, code FROM items WHERE code = 20 ORDER BY id;",
    );

    // DROP INDEX removes only the index.
    dp.exec_both("DROP INDEX idx_items_code;");
    dp.assert_query_eq(
        "sqlite_schema_after_drop_index",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );

    // DROP TABLE cascade-drops remaining indexes on `items`.
    dp.exec_both("DROP TABLE items;");
    dp.assert_query_eq(
        "sqlite_schema_after_drop_table",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );
    assert_vsqlite_integrity_ok(&mut dp.conn, "after_drop_table_cascade");
}

// ============================================================================
// 2. Differential Oracle: Secondary Index Lookups vs sqlite3 & Unindexed Shadow
// ============================================================================

#[test]
fn diff_index_oracle_queries_and_affinities() {
    let mut dp = DiffPair::new("index_oracle_queries");

    dp.exec_both(
        "CREATE TABLE t_idx (id INTEGER PRIMARY KEY, k INTEGER, s TEXT, r REAL, grp TEXT);
         CREATE TABLE t_raw (id INTEGER PRIMARY KEY, k INTEGER, s TEXT, r REAL, grp TEXT);
         INSERT INTO t_idx VALUES
             (1,  10,   'alpha', 1.5,   'A'),
             (2,  20,   'beta',  2.0,   'A'),
             (3,  10,   'gamma', 3.5,   'B'),
             (4,  NULL, 'alpha', 1.0,   'B'),
             (5,  30,   NULL,    NULL,  'A'),
             (6,  20,   'delta', 2.0,   NULL),
             (7,  -5,   'beta',  -0.5,  'C'),
             (8,  NULL, NULL,    0.0,   'C'),
             (9,  15,   'alpha', 15.0,  'A'),
             (10, 25,   'zeta',  10.0,  'B');
         INSERT INTO t_raw SELECT * FROM t_idx;
         CREATE INDEX idx_t_k ON t_idx (k);
         CREATE INDEX idx_t_s ON t_idx (s);
         CREATE INDEX idx_t_r ON t_idx (r);
         CREATE INDEX idx_t_grp_k ON t_idx (grp, k);",
    );

    let queries = [
        // Point lookups
        ("eq_int", "WHERE k = 10"),
        ("eq_neg", "WHERE k = -5"),
        ("eq_miss", "WHERE k = 999"),
        ("eq_text", "WHERE s = 'alpha'"),
        ("eq_real_from_int", "WHERE r = 2"),
        ("eq_int_from_real", "WHERE k = 10.0"),
        // Range scans
        ("lt_int", "WHERE k < 20"),
        ("le_int", "WHERE k <= 20"),
        ("gt_int", "WHERE k > 10"),
        ("ge_int", "WHERE k >= 20"),
        ("between_int", "WHERE k BETWEEN 10 AND 25"),
        ("range_real", "WHERE r >= 1.0 AND r <= 3.5"),
        ("range_text", "WHERE s >= 'beta' AND s < 'zeta'"),
        // Composite prefix lookups
        ("comp_eq_first", "WHERE grp = 'A'"),
        ("comp_eq_both", "WHERE grp = 'A' AND k = 10"),
        ("comp_eq_range", "WHERE grp = 'A' AND k >= 15"),
        ("comp_eq_between", "WHERE grp = 'B' AND k BETWEEN 5 AND 30"),
        ("comp_trailing_only", "WHERE k = 20"),
        // NULL semantics
        ("eq_null_returns_empty", "WHERE k = NULL"),
        ("is_null_int", "WHERE k IS NULL"),
        ("is_null_text", "WHERE s IS NULL"),
        ("is_null_real", "WHERE r IS NULL"),
        ("is_null_grp", "WHERE grp IS NULL"),
        ("is_not_null_int", "WHERE k IS NOT NULL"),
    ];

    for (label, where_clause) in queries {
        let q_idx = format!("SELECT id, k, s, r, grp FROM t_idx {where_clause} ORDER BY id;");
        let q_raw = format!("SELECT id, k, s, r, grp FROM t_raw {where_clause} ORDER BY id;");
        dp.assert_indexed_and_shadow_eq(label, &q_idx, &q_raw);
    }

    assert_vsqlite_integrity_ok(&mut dp.conn, "index_oracle_queries");
}

// ============================================================================
// 3. Atomic Secondary-Index Maintenance on INSERT / UPDATE / DELETE
// ============================================================================

#[test]
fn diff_index_maintenance_dml_and_halloween() {
    let mut dp = DiffPair::new("index_dml_maint");

    dp.exec_both(
        "CREATE TABLE m_idx (id INTEGER PRIMARY KEY, k INTEGER, tag TEXT);
         CREATE TABLE m_raw (id INTEGER PRIMARY KEY, k INTEGER, tag TEXT);
         CREATE UNIQUE INDEX idx_m_k_uniq ON m_idx (k);
         CREATE UNIQUE INDEX idx_m_raw_k_uniq ON m_raw (k);
         CREATE INDEX idx_m_tag ON m_idx (tag);
         CREATE INDEX idx_m_tag_k ON m_idx (tag, k);
         INSERT INTO m_idx VALUES (1, 10, 'x'), (2, 20, 'x'), (3, 30, 'y'), (4, NULL, 'z');
         INSERT INTO m_raw SELECT * FROM m_idx;",
    );

    // INSERT OR IGNORE (duplicate k = 20 ignored, new row inserted)
    dp.exec_both(
        "INSERT OR IGNORE INTO m_idx VALUES (5, 20, 'dup'), (6, 40, 'w');
         INSERT OR IGNORE INTO m_raw VALUES (5, 20, 'dup'), (6, 40, 'w');",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_insert_or_ignore",
        "SELECT id, k, tag FROM m_idx ORDER BY id;",
        "SELECT id, k, tag FROM m_raw ORDER BY id;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_insert_or_ignore_tag_lookup",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'dup' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'dup' ORDER BY id;",
    );

    // INSERT OR REPLACE (conflicts on UNIQUE k = 10 -> replaces row 1 with id = 7)
    dp.exec_both(
        "INSERT OR REPLACE INTO m_idx VALUES (7, 10, 'replaced');
         INSERT OR REPLACE INTO m_raw VALUES (7, 10, 'replaced');",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_insert_or_replace_old_tag",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'x' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'x' ORDER BY id;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_insert_or_replace_new_tag",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'replaced' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'replaced' ORDER BY id;",
    );

    // UPDATE indexed column (value moves from one index key to another)
    dp.exec_both(
        "UPDATE m_idx SET tag = 'moved' WHERE k = 30;
         UPDATE m_raw SET tag = 'moved' WHERE k = 30;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_update_old_key",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'y' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'y' ORDER BY id;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_update_new_key",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'moved' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'moved' ORDER BY id;",
    );

    // Halloween-safe bulk UPDATE on indexed column
    dp.exec_both(
        "UPDATE m_idx SET k = k + 100 WHERE k >= 10;
         UPDATE m_raw SET k = k + 100 WHERE k >= 10;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_halloween_k_bump",
        "SELECT id, k, tag FROM m_idx WHERE k >= 100 ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE k >= 100 ORDER BY id;",
    );

    // UPDATE modifying rowid (must keep secondary index rowid pointers valid!)
    dp.exec_both(
        "UPDATE m_idx SET id = id + 1000 WHERE tag = 'w';
         UPDATE m_raw SET id = id + 1000 WHERE tag = 'w';",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_update_rowid",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'w' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'w' ORDER BY id;",
    );

    // DELETE rows and verify old index entries are gone
    dp.exec_both(
        "DELETE FROM m_idx WHERE tag IN ('x', 'moved');
         DELETE FROM m_raw WHERE tag IN ('x', 'moved');",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_delete_full",
        "SELECT id, k, tag FROM m_idx ORDER BY id;",
        "SELECT id, k, tag FROM m_raw ORDER BY id;",
    );
    dp.assert_indexed_and_shadow_eq(
        "after_delete_lookup_deleted",
        "SELECT id, k, tag FROM m_idx WHERE tag = 'moved' ORDER BY id;",
        "SELECT id, k, tag FROM m_raw WHERE tag = 'moved' ORDER BY id;",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "index_dml_maint");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 4. UNIQUE Constraints, NULL Semantics & Atomic Statement-Level Rollback
// ============================================================================

#[test]
fn diff_unique_constraints_nulls_and_statement_rollback() {
    let mut dp = DiffPair::new("unique_rollback");

    dp.exec_both(
        "CREATE TABLE u_tbl (id INTEGER PRIMARY KEY, a INTEGER, b TEXT);
         CREATE UNIQUE INDEX idx_u_a ON u_tbl (a);
         CREATE UNIQUE INDEX idx_u_ab ON u_tbl (a, b);
         CREATE INDEX idx_u_b ON u_tbl (b);
         INSERT INTO u_tbl VALUES (1, 10, 'one'), (2, 20, 'two');",
    );

    // SQLite3 NULL semantics: multiple NULLs and (1, NULL), (1, NULL) do NOT violate UNIQUE.
    dp.exec_both(
        "INSERT INTO u_tbl VALUES (3, NULL, 'n1'), (4, NULL, 'n2');",
    );
    dp.exec_both(
        "CREATE TABLE u_comp (id INTEGER PRIMARY KEY, x INTEGER, y INTEGER);
         CREATE UNIQUE INDEX idx_u_comp_xy ON u_comp (x, y);
         INSERT INTO u_comp VALUES (1, 1, NULL), (2, 1, NULL), (3, NULL, NULL), (4, NULL, NULL);",
    );
    dp.assert_query_eq(
        "unique_allows_multiple_nulls",
        "SELECT id, x, y FROM u_comp ORDER BY id;",
    );

    // Autocommit: multi-row INSERT where the 2nd row violates UNIQUE must roll back ALL rows.
    dp.exec_both_err(
        "autocommit_multirow_insert_unique",
        "INSERT INTO u_tbl VALUES (5, 50, 'fifty'), (6, 10, 'dup_of_1');",
    );
    dp.assert_query_eq(
        "after_failed_autocommit_insert_table",
        "SELECT id, a, b FROM u_tbl ORDER BY id;",
    );
    dp.assert_query_eq(
        "after_failed_autocommit_insert_idx_b",
        "SELECT id, a, b FROM u_tbl WHERE b = 'fifty' ORDER BY id;",
    );

    // Autocommit: multi-row UPDATE where a later row violates UNIQUE must roll back ALL rows.
    dp.exec_both_err(
        "autocommit_multirow_update_unique",
        "UPDATE u_tbl SET a = 20, b = 'collided' WHERE id IN (1, 3);",
    );
    dp.assert_query_eq(
        "after_failed_autocommit_update_table",
        "SELECT id, a, b FROM u_tbl ORDER BY id;",
    );
    dp.assert_query_eq(
        "after_failed_autocommit_update_idx_b",
        "SELECT id, a, b FROM u_tbl WHERE b = 'collided' ORDER BY id;",
    );

    // Explicit transaction: failed multi-row INSERT rolls back ONLY the failed statement,
    // preserving earlier valid statements in the same transaction.
    dp.conn.execute("BEGIN;").expect("vsqlite BEGIN failed");
    dp.conn
        .execute("INSERT INTO u_tbl VALUES (10, 100, 'in_tx');")
        .expect("vsqlite valid tx insert failed");
    let vs_tx_err = dp
        .conn
        .execute("INSERT INTO u_tbl VALUES (11, 110, 'should_revert'), (12, 100, 'dup_in_tx');");
    assert!(
        vs_tx_err.is_err(),
        "[tx_multirow_insert_unique] vsqlite unexpectedly succeeded"
    );
    dp.conn.execute("COMMIT;").expect("vsqlite COMMIT failed");

    // Run the equivalent explicit transaction inside a single /usr/bin/sqlite3 session
    // via stdin (without -bail so the statement error does not skip COMMIT).
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(SQLITE3_BIN)
        .arg(&dp.sqlite3_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn /usr/bin/sqlite3 for tx rollback test");
    child
        .stdin
        .as_mut()
        .expect("stdin pipe")
        .write_all(
            b"BEGIN;\n\
              INSERT INTO u_tbl VALUES (10, 100, 'in_tx');\n\
              INSERT INTO u_tbl VALUES (11, 110, 'should_revert'), (12, 100, 'dup_in_tx');\n\
              COMMIT;\n",
        )
        .expect("write to sqlite3 stdin failed");
    let c_tx_out = child.wait_with_output().expect("wait sqlite3 failed");
    let c_tx_stderr = String::from_utf8_lossy(&c_tx_out.stderr);
    assert!(
        c_tx_stderr.contains("UNIQUE constraint failed"),
        "expected sqlite3 UNIQUE constraint error inside transaction, got stderr: {c_tx_stderr}"
    );
    dp.assert_query_eq(
        "after_tx_stmt_rollback_table",
        "SELECT id, a, b FROM u_tbl ORDER BY id;",
    );
    dp.assert_query_eq(
        "after_tx_stmt_rollback_idx_b",
        "SELECT id, a, b FROM u_tbl WHERE b = 'should_revert' ORDER BY id;",
    );
    dp.assert_query_eq(
        "after_tx_stmt_rollback_kept_row",
        "SELECT id, a, b FROM u_tbl WHERE a = 100 ORDER BY id;",
    );

    // CREATE UNIQUE INDEX on a table with existing duplicate non-NULL rows fails cleanly.
    dp.exec_both(
        "CREATE TABLE dups (id INTEGER PRIMARY KEY, val TEXT);
         INSERT INTO dups VALUES (1, 'dup'), (2, 'ok'), (3, 'dup');",
    );
    dp.exec_both_err(
        "create_unique_index_on_dups",
        "CREATE UNIQUE INDEX idx_dups_val ON dups (val);",
    );
    dp.assert_query_eq(
        "schema_after_failed_unique_index",
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );
    dp.assert_query_eq(
        "data_after_failed_unique_index",
        "SELECT id, val FROM dups ORDER BY id;",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "unique_rollback");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 5. Multi-Table Joins, Aliases, Self-Joins, USING & EXPLAIN QUERY PLAN
// ============================================================================

#[test]
fn diff_joins_and_explain_plan() {
    let mut dp = DiffPair::new("joins_diff");

    dp.exec_both(
        "CREATE TABLE dept (dept_id INTEGER PRIMARY KEY, dname TEXT);
         CREATE TABLE emp (emp_id INTEGER PRIMARY KEY, ename TEXT, dept_id INTEGER, mgr_id INTEGER, rank_num REAL);
         CREATE TABLE proj (proj_id INTEGER PRIMARY KEY, dept_id INTEGER, pname TEXT);

         INSERT INTO dept VALUES (1, 'eng'), (2, 'sales'), (3, 'empty');
         INSERT INTO emp VALUES
             (10, 'alice', 1,    NULL, 1.0),
             (11, 'bob',   1,    10,   2.0),
             (12, 'carol', 2,    10,   2.0),
             (13, 'dave',  NULL, 10,   3.0),
             (14, 'eve',   99,   11,   1.0);
         INSERT INTO proj VALUES
             (100, 1, 'db'),
             (101, 1, 'cli'),
             (102, 2, 'crm');",
    );

    // EXPLAIN QUERY PLAN: equi-join uses HASH JOIN, non-equi/CROSS uses NESTED LOOP JOIN.
    let hash_plan = explain_detail(
        &mut dp.conn,
        "SELECT emp.ename, dept.dname FROM emp INNER JOIN dept ON emp.dept_id = dept.dept_id;",
    );
    assert!(
        hash_plan.contains("HASH JOIN"),
        "expected HASH JOIN for equi-join, got:\n{hash_plan}"
    );

    let nl_plan = explain_detail(
        &mut dp.conn,
        "SELECT e.ename, d.dname FROM emp AS e JOIN dept AS d ON e.rank_num < d.dept_id;",
    );
    assert!(
        nl_plan.contains("NESTED LOOP JOIN"),
        "expected NESTED LOOP JOIN for non-equi join, got:\n{nl_plan}"
    );

    let cross_plan = explain_detail(
        &mut dp.conn,
        "SELECT e.ename, d.dname FROM emp e CROSS JOIN dept d;",
    );
    assert!(
        cross_plan.contains("NESTED LOOP JOIN"),
        "expected NESTED LOOP JOIN for CROSS JOIN, got:\n{cross_plan}"
    );

    let queries = [
        (
            "inner_join",
            "SELECT e.emp_id, e.ename, d.dname
             FROM emp AS e INNER JOIN dept AS d ON e.dept_id = d.dept_id
             ORDER BY e.emp_id;",
        ),
        (
            "left_join_null_padded",
            "SELECT e.emp_id, e.ename, d.dname
             FROM emp e LEFT JOIN dept d ON e.dept_id = d.dept_id
             ORDER BY e.emp_id;",
        ),
        (
            "left_outer_join_keyword",
            "SELECT d.dept_id, d.dname, e.ename
             FROM dept d LEFT OUTER JOIN emp e ON d.dept_id = e.dept_id
             ORDER BY d.dept_id, e.emp_id;",
        ),
        (
            "cross_join",
            "SELECT e.emp_id, d.dept_id
             FROM emp e CROSS JOIN dept d
             ORDER BY e.emp_id, d.dept_id;",
        ),
        (
            "comma_join",
            "SELECT e.emp_id, d.dname
             FROM emp e, dept d
             WHERE e.dept_id = d.dept_id
             ORDER BY e.emp_id;",
        ),
        (
            "three_way_join",
            "SELECT e.emp_id, d.dname, p.pname
             FROM emp e
             INNER JOIN dept d ON e.dept_id = d.dept_id
             INNER JOIN proj p ON d.dept_id = p.dept_id
             ORDER BY e.emp_id, p.proj_id;",
        ),
        (
            "self_join",
            "SELECT e.ename, m.ename AS manager
             FROM emp e LEFT JOIN emp m ON e.mgr_id = m.emp_id
             ORDER BY e.emp_id;",
        ),
        (
            "qualified_star",
            "SELECT d.*, e.ename
             FROM dept d LEFT JOIN emp e ON d.dept_id = e.dept_id
             ORDER BY d.dept_id, e.emp_id;",
        ),
        (
            "join_using",
            "SELECT emp.emp_id, dept.dname
             FROM emp JOIN dept USING (dept_id)
             ORDER BY emp.emp_id;",
        ),
        (
            "hash_join_numeric_equality",
            "SELECT e.emp_id, d.dept_id
             FROM emp e INNER JOIN dept d ON e.rank_num = d.dept_id
             ORDER BY e.emp_id, d.dept_id;",
        ),
        (
            "non_equi_join",
            "SELECT e.emp_id, d.dept_id
             FROM emp e INNER JOIN dept d ON e.rank_num < d.dept_id
             ORDER BY e.emp_id, d.dept_id;",
        ),
    ];

    for (label, sql) in queries {
        dp.assert_query_eq(label, sql);
    }
}

// ============================================================================
// 6. Subqueries: Scalar, IN/NOT IN (with NULLs), EXISTS/NOT EXISTS, Derived Table
// ============================================================================

#[test]
fn diff_subqueries() {
    let mut dp = DiffPair::new("subqueries_diff");

    dp.exec_both(
        "CREATE TABLE a (id INTEGER PRIMARY KEY, x INTEGER, label TEXT);
         CREATE TABLE b (id INTEGER PRIMARY KEY, y INTEGER);
         CREATE TABLE b_null (id INTEGER PRIMARY KEY, y INTEGER);
         CREATE TABLE empty_t (id INTEGER PRIMARY KEY, z INTEGER);

         INSERT INTO a VALUES (1, 10, 'ten'), (2, 20, 'twenty'), (3, 30, 'thirty'), (4, NULL, 'null');
         INSERT INTO b VALUES (1, 10), (2, 30);
         INSERT INTO b_null VALUES (1, 10), (2, NULL);",
    );

    let queries = [
        (
            "scalar_subquery_in_select",
            "SELECT id, (SELECT y FROM b WHERE id = 1) AS first_y FROM a ORDER BY id;",
        ),
        (
            "scalar_subquery_empty_is_null",
            "SELECT id, (SELECT z FROM empty_t) AS empty_z FROM a ORDER BY id;",
        ),
        (
            "scalar_subquery_in_where",
            "SELECT id, label FROM a WHERE x = (SELECT y FROM b WHERE id = 2) ORDER BY id;",
        ),
        (
            "in_subquery",
            "SELECT id, x FROM a WHERE x IN (SELECT y FROM b) ORDER BY id;",
        ),
        (
            "not_in_subquery_no_nulls",
            "SELECT id, x FROM a WHERE x NOT IN (SELECT y FROM b) ORDER BY id;",
        ),
        (
            "in_subquery_with_nulls",
            "SELECT id, x FROM a WHERE x IN (SELECT y FROM b_null) ORDER BY id;",
        ),
        (
            "not_in_subquery_with_nulls",
            "SELECT id, x FROM a WHERE x NOT IN (SELECT y FROM b_null) ORDER BY id;",
        ),
        (
            "not_in_empty_subquery",
            "SELECT id, x FROM a WHERE x NOT IN (SELECT z FROM empty_t) ORDER BY id;",
        ),
        (
            "exists_non_empty",
            "SELECT id FROM a WHERE EXISTS (SELECT 1 FROM b) ORDER BY id;",
        ),
        (
            "exists_empty",
            "SELECT id FROM a WHERE EXISTS (SELECT 1 FROM empty_t) ORDER BY id;",
        ),
        (
            "not_exists_empty",
            "SELECT id FROM a WHERE NOT EXISTS (SELECT 1 FROM empty_t) ORDER BY id;",
        ),
        (
            "derived_table",
            "SELECT sub.id, sub.x
             FROM (SELECT id, x FROM a WHERE x >= 20) AS sub
             ORDER BY sub.id;",
        ),
    ];

    for (label, sql) in queries {
        dp.assert_query_eq(label, sql);
    }
}

// ============================================================================
// 7. Bidirectional `.db` Interop (Multi-Page B-Trees + Indexes)
// ============================================================================

#[test]
fn interop_vsqlite_to_sqlite3_multipage_indexes() {
    let dir = TempDir::new("interop_v_to_c_idx");
    let db_path = dir.db_path("v_to_c.db");

    let expected_all;
    let expected_eq;
    let expected_comp;
    let expected_schema;

    {
        let mut conn = Connection::open(&db_path).expect("vsqlite open failed");
        conn.execute(
            "CREATE TABLE records (
                id INTEGER PRIMARY KEY,
                grp TEXT,
                seq INTEGER,
                code TEXT,
                payload TEXT
            );
            CREATE INDEX idx_rec_seq ON records (seq);
            CREATE INDEX idx_rec_grp_seq ON records (grp, seq);
            CREATE UNIQUE INDEX idx_rec_code ON records (code);",
        )
        .expect("vsqlite DDL failed");

        // Insert 260 rows with enough payload text to span multiple B-tree pages.
        let mut batch = String::from("BEGIN;");
        for i in 1..=260 {
            let grp = match i % 4 {
                0 => "alpha",
                1 => "beta",
                2 => "gamma",
                _ => "delta",
            };
            let seq = (i * 37) % 260;
            let code = if i % 13 == 0 {
                "NULL".to_string()
            } else {
                format!("'C{:04}'", i)
            };
            let payload = format!("'row_{i}_payload_{}'", "x".repeat(60));
            batch.push_str(&format!(
                "INSERT INTO records VALUES ({i}, '{grp}', {seq}, {code}, {payload});"
            ));
        }
        batch.push_str("COMMIT;");
        conn.execute(&batch).expect("vsqlite bulk insert failed");

        // Perform updates & deletes across multiple pages.
        conn.execute(
            "UPDATE records SET grp = 'updated', seq = seq + 1000 WHERE id BETWEEN 10 AND 25;
             DELETE FROM records WHERE id IN (5, 50, 150, 250);",
        )
        .expect("vsqlite update/delete failed");

        expected_all = conn
            .query("SELECT id, grp, seq, code FROM records ORDER BY id;")
            .expect("vsqlite select all")
            .rows;
        expected_eq = conn
            .query("SELECT id, grp, seq FROM records WHERE seq BETWEEN 100 AND 140 ORDER BY id;")
            .expect("vsqlite select range")
            .rows;
        expected_comp = conn
            .query("SELECT id, grp, seq FROM records WHERE grp = 'alpha' AND seq >= 150 ORDER BY id;")
            .expect("vsqlite select comp")
            .rows;
        expected_schema = conn
            .query("SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;")
            .expect("vsqlite select schema")
            .rows;

        assert_vsqlite_integrity_ok(&mut conn, "v_to_c_before_checkpoint");
        conn.checkpoint().expect("vsqlite checkpoint failed");
        drop(conn);
    }

    assert_sqlite3_integrity_ok(&db_path);

    let c_all = sqlite3_query(&db_path, "SELECT id, grp, seq, code FROM records ORDER BY id;");
    assert_rows_eq("v_to_c_all", &c_all, &expected_all);

    let c_eq = sqlite3_query(
        &db_path,
        "SELECT id, grp, seq FROM records WHERE seq BETWEEN 100 AND 140 ORDER BY id;",
    );
    assert_rows_eq("v_to_c_range", &c_eq, &expected_eq);

    let c_comp = sqlite3_query(
        &db_path,
        "SELECT id, grp, seq FROM records WHERE grp = 'alpha' AND seq >= 150 ORDER BY id;",
    );
    assert_rows_eq("v_to_c_comp", &c_comp, &expected_comp);

    let c_schema = sqlite3_query(
        &db_path,
        "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
    );
    assert_rows_eq("v_to_c_schema", &c_schema, &expected_schema);
}

#[test]
fn interop_sqlite3_to_vsqlite_multipage_indexes() {
    let dir = TempDir::new("interop_c_to_v_idx");
    let db_path = dir.db_path("c_to_v.db");

    // Step 1: C sqlite3 builds a multi-page table with single, composite, and UNIQUE indexes.
    let mut setup = String::from(
        "CREATE TABLE records (
            id INTEGER PRIMARY KEY,
            grp TEXT,
            seq INTEGER,
            code TEXT,
            payload TEXT
        );
        CREATE INDEX idx_rec_seq ON records (seq);
        CREATE INDEX idx_rec_grp_seq ON records (grp, seq);
        CREATE UNIQUE INDEX idx_rec_code ON records (code);
        BEGIN;",
    );
    for i in 1..=260 {
        let grp = match i % 4 {
            0 => "alpha",
            1 => "beta",
            2 => "gamma",
            _ => "delta",
        };
        let seq = (i * 29) % 260;
        let code = if i % 11 == 0 {
            "NULL".to_string()
        } else {
            format!("'K{:04}'", i)
        };
        let payload = format!("'c_row_{i}_{}'", "y".repeat(60));
        setup.push_str(&format!(
            "INSERT INTO records VALUES ({i}, '{grp}', {seq}, {code}, {payload});"
        ));
    }
    setup.push_str("COMMIT;");
    sqlite3_exec(&db_path, &setup).expect("sqlite3 setup failed");
    assert_sqlite3_integrity_ok(&db_path);

    let c_range = sqlite3_query(
        &db_path,
        "SELECT id, grp, seq FROM records WHERE seq BETWEEN 80 AND 120 ORDER BY id;",
    );
    let c_comp = sqlite3_query(
        &db_path,
        "SELECT id, grp, seq FROM records WHERE grp = 'beta' AND seq >= 100 ORDER BY id;",
    );
    let c_uniq = sqlite3_query(
        &db_path,
        "SELECT id, code FROM records WHERE code = 'K0100' ORDER BY id;",
    );

    // Step 2: vsqlite opens the C-created DB, passes integrity_check, uses indexes, and mutates.
    let expected_after_dml;
    {
        let mut conn = Connection::open(&db_path).expect("vsqlite open of C db failed");
        assert_vsqlite_integrity_ok(&mut conn, "c_to_v_initial");

        let p_range = explain_detail(
            &mut conn,
            "SELECT id, grp, seq FROM records WHERE seq BETWEEN 80 AND 120 ORDER BY id;",
        );
        assert!(
            p_range.contains("USING INDEX idx_rec_seq"),
            "expected USING INDEX idx_rec_seq on C db, got:\n{p_range}"
        );
        let p_comp = explain_detail(
            &mut conn,
            "SELECT id, grp, seq FROM records WHERE grp = 'beta' AND seq >= 100 ORDER BY id;",
        );
        assert!(
            p_comp.contains("USING INDEX idx_rec_grp_seq"),
            "expected USING INDEX idx_rec_grp_seq on C db, got:\n{p_comp}"
        );

        let v_range = conn
            .query("SELECT id, grp, seq FROM records WHERE seq BETWEEN 80 AND 120 ORDER BY id;")
            .expect("vsqlite range query failed")
            .rows;
        assert_rows_eq("c_to_v_range", &v_range, &c_range);

        let v_comp = conn
            .query("SELECT id, grp, seq FROM records WHERE grp = 'beta' AND seq >= 100 ORDER BY id;")
            .expect("vsqlite comp query failed")
            .rows;
        assert_rows_eq("c_to_v_comp", &v_comp, &c_comp);

        let v_uniq = conn
            .query("SELECT id, code FROM records WHERE code = 'K0100' ORDER BY id;")
            .expect("vsqlite uniq query failed")
            .rows;
        assert_rows_eq("c_to_v_uniq", &v_uniq, &c_uniq);

        // Mutate the C-created indexed DB from vsqlite and checkpoint back.
        conn.execute(
            "INSERT INTO records VALUES (300, 'beta', 150, 'K0300', 'from_vsqlite');
             UPDATE records SET grp = 'beta', seq = 155 WHERE id = 1;
             DELETE FROM records WHERE id = 100;",
        )
        .expect("vsqlite DML on C db failed");
        assert_vsqlite_integrity_ok(&mut conn, "c_to_v_after_dml");

        expected_after_dml = conn
            .query("SELECT id, grp, seq, code FROM records WHERE grp = 'beta' AND seq >= 100 ORDER BY id;")
            .expect("vsqlite post-DML query failed")
            .rows;

        conn.checkpoint().expect("vsqlite checkpoint failed");
        drop(conn);
    }

    // Step 3: C sqlite3 validates the vsqlite-mutated database.
    assert_sqlite3_integrity_ok(&db_path);
    let c_after_dml = sqlite3_query(
        &db_path,
        "SELECT id, grp, seq, code FROM records WHERE grp = 'beta' AND seq >= 100 ORDER BY id;",
    );
    assert_rows_eq("c_to_v_to_c_after_dml", &c_after_dml, &expected_after_dml);
}
