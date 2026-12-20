//! Comprehensive differential SQL and bidirectional `.db` interoperability
//! test suite for aggregates, `GROUP BY`/`HAVING`/`DISTINCT`, compound queries,
//! extended expressions & scalar functions, views (lifecycle, interop, cycles),
//! pragmas, and mini-batch vs row-by-row execution equivalence.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use vsqlite_sql::{Connection, SqlError, Value};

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
        let path = std::env::temp_dir().join(format!("vsqlite_aggviews_{name}_{pid}_{id}"));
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

    fn assert_query_both_err(&mut self, label: &str, sql: &str) {
        let vs = self.conn.query(sql);
        let cs = sqlite3_exec(&self.sqlite3_path, sql);
        assert!(
            vs.is_err(),
            "[{label}] vsqlite query unexpectedly succeeded for `{sql}`: {:?}",
            vs.ok()
        );
        assert!(
            cs.is_err(),
            "[{label}] sqlite3 query unexpectedly succeeded for `{sql}`: {:?}",
            cs.ok()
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
// 1. Ungrouped Aggregates & Empty / All-NULL / Mixed Tables
// ============================================================================

#[test]
fn diff_aggregates_ungrouped_and_empty() {
    let mut dp = DiffPair::new("agg_ungrouped_empty");

    dp.exec_both("CREATE TABLE nums (id INTEGER PRIMARY KEY, grp TEXT, val INTEGER, tag TEXT);");
    dp.exec_both("CREATE TABLE empty_t (id INTEGER PRIMARY KEY, grp TEXT, val INTEGER);");
    dp.exec_both("CREATE TABLE all_null (id INTEGER PRIMARY KEY, v INTEGER, t TEXT);");
    dp.exec_both("CREATE TABLE mixed (id INTEGER PRIMARY KEY, v);");

    // Populated table with duplicates and NULLs.
    dp.exec_both(
        "INSERT INTO nums (id, grp, val, tag) VALUES \
         (1, 'a', 10, 'x'), \
         (2, 'a', 10, 'y'), \
         (3, 'a', 20, NULL), \
         (4, 'b', 30, 'x'), \
         (5, 'b', NULL, 'z'), \
         (6, NULL, 40, 'w'), \
         (7, NULL, 40, 'x');",
    );

    // All-NULL values.
    dp.exec_both(
        "INSERT INTO all_null (id, v, t) VALUES (1, NULL, NULL), (2, NULL, NULL), (3, NULL, NULL);",
    );

    // Mixed int / real / text / NULL values.
    dp.exec_both(
        "INSERT INTO mixed (id, v) VALUES \
         (1, 10), (2, 2.5), (3, '15'), (4, 'abc'), (5, NULL), (6, 10), (7, 10.0);",
    );

    // Populated table ungrouped aggregates.
    dp.assert_query_eq(
        "populated_all_aggs",
        "SELECT COUNT(*), COUNT(val), COUNT(DISTINCT val), SUM(val), SUM(DISTINCT val), \
         TOTAL(val), AVG(val), MIN(val), MAX(val), GROUP_CONCAT(tag) FROM nums;",
    );
    dp.assert_query_eq(
        "populated_group_concat_sep",
        "SELECT GROUP_CONCAT(tag, '|'), GROUP_CONCAT(val, ';') FROM nums;",
    );
    dp.assert_query_eq(
        "populated_count_distinct_tag",
        "SELECT COUNT(tag), COUNT(DISTINCT tag), MIN(tag), MAX(tag) FROM nums;",
    );

    // All-NULL table ungrouped aggregates.
    dp.assert_query_eq(
        "all_null_aggs",
        "SELECT COUNT(*), COUNT(v), COUNT(DISTINCT v), SUM(v), SUM(DISTINCT v), \
         TOTAL(v), AVG(v), MIN(v), MAX(v), GROUP_CONCAT(t) FROM all_null;",
    );

    // Mixed int/real/text table ungrouped aggregates.
    dp.assert_query_eq(
        "mixed_aggs",
        "SELECT COUNT(*), COUNT(v), COUNT(DISTINCT v), SUM(v), SUM(DISTINCT v), \
         TOTAL(v), AVG(v), MIN(v), MAX(v) FROM mixed;",
    );

    // EMPTY table: ungrouped returns 1 row.
    let empty_rows = dp.assert_query_eq(
        "empty_ungrouped",
        "SELECT COUNT(*), COUNT(val), COUNT(DISTINCT val), SUM(val), SUM(DISTINCT val), \
         TOTAL(val), AVG(val), MIN(val), MAX(val), GROUP_CONCAT(grp) FROM empty_t;",
    );
    assert_eq!(empty_rows.len(), 1);
    assert_eq!(empty_rows[0][0], Value::Integer(0)); // COUNT(*)
    assert_eq!(empty_rows[0][1], Value::Integer(0)); // COUNT(val)
    assert_eq!(empty_rows[0][2], Value::Integer(0)); // COUNT(DISTINCT val)
    assert_eq!(empty_rows[0][3], Value::Null); // SUM(val)
    assert_eq!(empty_rows[0][4], Value::Null); // SUM(DISTINCT val)
    assert_eq!(empty_rows[0][5], Value::Real(0.0)); // TOTAL(val)
    assert_eq!(empty_rows[0][6], Value::Null); // AVG(val)
    assert_eq!(empty_rows[0][7], Value::Null); // MIN(val)
    assert_eq!(empty_rows[0][8], Value::Null); // MAX(val)
    assert_eq!(empty_rows[0][9], Value::Null); // GROUP_CONCAT(grp)

    // EMPTY table: grouped returns 0 rows.
    let empty_grouped = dp.assert_query_eq(
        "empty_grouped",
        "SELECT grp, COUNT(*), SUM(val) FROM empty_t GROUP BY grp;",
    );
    assert!(empty_grouped.is_empty());

    // Filtered-to-empty ungrouped vs grouped.
    dp.assert_query_eq(
        "filtered_empty_ungrouped",
        "SELECT COUNT(*), SUM(val), TOTAL(val), AVG(val), MIN(val), MAX(val) \
         FROM nums WHERE val > 999;",
    );
    dp.assert_query_eq(
        "filtered_empty_grouped",
        "SELECT grp, COUNT(*) FROM nums WHERE val > 999 GROUP BY grp;",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "agg_ungrouped_empty");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 2. GROUP BY, HAVING, DISTINCT, ORDER BY on Aggregates & Aliases
// ============================================================================

#[test]
fn diff_group_by_having_distinct_order() {
    let mut dp = DiffPair::new("group_having_distinct");

    dp.exec_both(
        "CREATE TABLE sales (id INTEGER PRIMARY KEY, dept TEXT, region TEXT, amount, qty INTEGER);",
    );
    dp.exec_both(
        "INSERT INTO sales (id, dept, region, amount, qty) VALUES \
         (1, 'eng', 'west', 100, 1), \
         (2, 'eng', 'west', 200, 2), \
         (3, 'eng', 'east', 150, 1), \
         (4, 'ops', 'west', 50, 1), \
         (5, 'ops', 'east', NULL, 2), \
         (6, NULL, 'west', 75, 1), \
         (7, NULL, 'west', 25, 3), \
         (8, 'sales', 'west', 1, 1), \
         (9, 'sales', 'east', 1.0, 2);",
    );

    // Single column GROUP BY with NULL group key and ORDER BY.
    dp.assert_query_eq(
        "group_single_null_key",
        "SELECT dept, COUNT(*), SUM(amount), TOTAL(amount), AVG(amount), MIN(amount), MAX(amount) \
         FROM sales GROUP BY dept ORDER BY dept ASC;",
    );

    // Multi-column GROUP BY.
    dp.assert_query_eq(
        "group_multi_col",
        "SELECT dept, region, COUNT(*), SUM(qty) FROM sales \
         GROUP BY dept, region ORDER BY dept ASC, region ASC;",
    );

    // GROUP BY expression.
    dp.assert_query_eq(
        "group_expr",
        "SELECT qty % 2 AS parity, COUNT(*), SUM(amount) FROM sales \
         GROUP BY qty % 2 ORDER BY parity ASC;",
    );

    // GROUP BY ordinal.
    dp.assert_query_eq(
        "group_ordinal",
        "SELECT dept, region, COUNT(*) AS cnt FROM sales \
         GROUP BY 1, 2 ORDER BY cnt DESC, 1 ASC, 2 ASC;",
    );

    // GROUP BY alias.
    dp.assert_query_eq(
        "group_alias",
        "SELECT LOWER(region) AS reg, COUNT(*) AS n, SUM(qty) AS sq FROM sales \
         GROUP BY reg ORDER BY reg ASC;",
    );

    // 1 vs 1.0 group key equivalence.
    dp.assert_query_eq(
        "group_int_real_equiv",
        "SELECT COUNT(*) FROM sales WHERE dept = 'sales' GROUP BY amount;",
    );
    dp.assert_query_eq(
        "group_int_real_equiv_multi",
        "SELECT k, COUNT(*) FROM (SELECT 1 AS k UNION ALL SELECT 1.0 AS k UNION ALL SELECT 2 AS k) \
         GROUP BY k ORDER BY k ASC;",
    );

    // HAVING with aggregates.
    dp.assert_query_eq(
        "having_agg",
        "SELECT dept, COUNT(*) AS cnt, SUM(qty) AS total_qty FROM sales \
         GROUP BY dept HAVING COUNT(*) >= 2 AND SUM(qty) > 3 ORDER BY dept ASC;",
    );

    // HAVING with alias.
    dp.assert_query_eq(
        "having_alias",
        "SELECT dept, SUM(amount) AS s FROM sales \
         GROUP BY dept HAVING s > 100 ORDER BY s DESC;",
    );

    // Ungrouped HAVING (true and false predicates).
    dp.assert_query_eq(
        "having_ungrouped_true",
        "SELECT COUNT(*), SUM(qty) FROM sales HAVING COUNT(*) > 5;",
    );
    dp.assert_query_eq(
        "having_ungrouped_false",
        "SELECT COUNT(*), SUM(qty) FROM sales HAVING COUNT(*) > 100;",
    );

    // ORDER BY on aggregate expression and alias.
    dp.assert_query_eq(
        "order_by_agg_expr",
        "SELECT dept, SUM(qty) AS sq FROM sales \
         GROUP BY dept ORDER BY SUM(qty) DESC, dept ASC;",
    );
    dp.assert_query_eq(
        "order_by_alias",
        "SELECT dept, COUNT(*) AS cnt FROM sales \
         GROUP BY dept ORDER BY cnt ASC, dept ASC;",
    );

    // SELECT DISTINCT (single, multi-column, with NULLs, ORDER BY, LIMIT).
    dp.assert_query_eq(
        "distinct_single",
        "SELECT DISTINCT dept FROM sales ORDER BY dept ASC;",
    );
    dp.assert_query_eq(
        "distinct_multi",
        "SELECT DISTINCT dept, region FROM sales ORDER BY dept ASC, region ASC;",
    );
    dp.assert_query_eq(
        "distinct_limit",
        "SELECT DISTINCT region FROM sales ORDER BY region DESC LIMIT 1;",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "group_having_distinct");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 3. Compound Queries (UNION, UNION ALL, INTERSECT, EXCEPT)
// ============================================================================

#[test]
fn diff_compound_queries() {
    let mut dp = DiffPair::new("compound_queries");

    dp.exec_both("CREATE TABLE a (id INTEGER PRIMARY KEY, x INTEGER, y TEXT);");
    dp.exec_both("CREATE TABLE b (id INTEGER PRIMARY KEY, x INTEGER, y TEXT);");
    dp.exec_both(
        "INSERT INTO a (id, x, y) VALUES \
         (1, 10, 'p'), (2, 20, 'q'), (3, 20, 'q'), (4, 30, 'r'), (5, NULL, 'n');",
    );
    dp.exec_both(
        "INSERT INTO b (id, x, y) VALUES \
         (1, 20, 'q'), (2, 30, 'r'), (3, 40, 's'), (4, NULL, 'n');",
    );

    dp.assert_query_eq(
        "union",
        "SELECT x, y FROM a UNION SELECT x, y FROM b ORDER BY x ASC, y ASC;",
    );
    dp.assert_query_eq(
        "union_all",
        "SELECT x, y FROM a UNION ALL SELECT x, y FROM b ORDER BY x ASC, y ASC;",
    );
    dp.assert_query_eq(
        "intersect",
        "SELECT x, y FROM a INTERSECT SELECT x, y FROM b ORDER BY x ASC, y ASC;",
    );
    dp.assert_query_eq(
        "except",
        "SELECT x, y FROM a EXCEPT SELECT x, y FROM b ORDER BY x ASC, y ASC;",
    );

    // Chained compound queries.
    dp.assert_query_eq(
        "chained_union_except",
        "SELECT x FROM a UNION SELECT x FROM b EXCEPT SELECT 30 ORDER BY x ASC;",
    );
    dp.assert_query_eq(
        "chained_union_all_intersect",
        "SELECT x FROM a UNION ALL SELECT 40 INTERSECT SELECT x FROM b ORDER BY x ASC;",
    );

    // Compound with ORDER BY, LIMIT, OFFSET.
    dp.assert_query_eq(
        "compound_order_limit_offset",
        "SELECT x FROM a UNION SELECT x FROM b ORDER BY x DESC LIMIT 2 OFFSET 1;",
    );

    // Arity mismatch must fail in both engines.
    dp.assert_query_both_err(
        "compound_arity_mismatch_union",
        "SELECT x, y FROM a UNION SELECT x FROM b;",
    );
    dp.assert_query_both_err(
        "compound_arity_mismatch_intersect",
        "SELECT x FROM a INTERSECT SELECT x, y FROM b;",
    );
    dp.assert_query_both_err(
        "compound_arity_mismatch_except",
        "SELECT x, y FROM a EXCEPT SELECT x FROM b;",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "compound_queries");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 4. Extended Expressions & Scalar Functions
// ============================================================================

#[test]
fn diff_extended_expressions_and_scalar_functions() {
    let mut dp = DiffPair::new("expr_scalar_funcs");

    dp.exec_both(
        "CREATE TABLE items (id INTEGER PRIMARY KEY, s TEXT, n INTEGER, r REAL, b BLOB);",
    );
    dp.exec_both(
        "INSERT INTO items (id, s, n, r, b) VALUES \
         (1, 'Hello World', -42, 3.14159, X'DEADBEEF'), \
         (2, '  abc_def%100  ', 0, -2.55, X'00FF'), \
         (3, 'SQLite3', 7, 12.0, X''), \
         (4, NULL, NULL, NULL, NULL);",
    );

    // CASE (simple & searched).
    dp.assert_query_eq(
        "case_simple",
        "SELECT id, CASE n WHEN -42 THEN 'neg' WHEN 0 THEN 'zero' ELSE 'other' END \
         FROM items ORDER BY id;",
    );
    dp.assert_query_eq(
        "case_searched",
        "SELECT id, CASE WHEN n IS NULL THEN 'null' WHEN n < 0 THEN 'lt0' WHEN n = 0 THEN 'eq0' END \
         FROM items ORDER BY id;",
    );

    // CAST.
    dp.assert_query_eq(
        "cast_types",
        "SELECT CAST('42' AS INTEGER), CAST('3.5' AS REAL), CAST(123 AS TEXT), \
         CAST(3.9 AS INTEGER), CAST(NULL AS TEXT), TYPEOF(CAST(5 AS REAL));",
    );

    // COALESCE, IFNULL, NULLIF.
    dp.assert_query_eq(
        "null_funcs",
        "SELECT id, COALESCE(s, 'fallback'), COALESCE(NULL, NULL, n, -1), \
         IFNULL(n, 999), NULLIF(n, 0), NULLIF(n, 7) FROM items ORDER BY id;",
    );

    // LIKE (with ESCAPE) and NOT LIKE.
    dp.assert_query_eq(
        "like_escape",
        "SELECT id, s LIKE 'hello%', s LIKE '%DEF!%100%' ESCAPE '!', \
         s LIKE '%!_%' ESCAPE '!', s NOT LIKE 'SQL%' FROM items ORDER BY id;",
    );

    // GLOB (*, ?, [a-z], [^a-z], NOT GLOB).
    dp.assert_query_eq(
        "glob_ops",
        "SELECT 'abc' GLOB 'a*c', 'abc' GLOB 'a?c', 'abc' GLOB 'A*c', \
         'foo' GLOB '[a-z]*', 'Foo' GLOB '[a-z]*', 'Foo' GLOB '[^a-z]*', \
         'xyz' NOT GLOB 'a*';",
    );

    // Function forms: LIKE(...) and GLOB(...).
    dp.assert_query_eq(
        "like_glob_func_forms",
        "SELECT LIKE('h%d', 'Hello World'), LIKE('a!_b', 'a_b', '!'), \
         GLOB('S*3', 'SQLite3'), GLOB('s*3', 'SQLite3');",
    );

    // LENGTH, SUBSTR, SUBSTRING.
    dp.assert_query_eq(
        "length_substr",
        "SELECT id, LENGTH(s), LENGTH(b), SUBSTR(s, 1, 5), SUBSTR(s, -5), \
         SUBSTRING(s, 3, 4) FROM items ORDER BY id;",
    );

    // ABS, LOWER, UPPER.
    dp.assert_query_eq(
        "abs_lower_upper",
        "SELECT id, ABS(n), ABS(r), LOWER(s), UPPER(s) FROM items ORDER BY id;",
    );

    // TRIM, LTRIM, RTRIM (1 & 2 args).
    dp.assert_query_eq(
        "trim_funcs",
        "SELECT TRIM('  hi  '), LTRIM('  hi  '), RTRIM('  hi  '), \
         TRIM('xxhixx', 'x'), LTRIM('xxhixx', 'x'), RTRIM('xxhixx', 'x');",
    );

    // REPLACE, INSTR.
    dp.assert_query_eq(
        "replace_instr",
        "SELECT REPLACE('hello world', 'world', 'sqlite'), \
         INSTR('hello world', 'world'), INSTR('hello', 'z'), INSTR(NULL, 'a');",
    );

    // ROUND (1 & 2 args).
    dp.assert_query_eq(
        "round_funcs",
        "SELECT ROUND(3.14159), ROUND(3.14159, 2), ROUND(-2.55, 1), ROUND(12.345, 0), ROUND(NULL);",
    );

    // TYPEOF, HEX, ZEROBLOB.
    dp.assert_query_eq(
        "typeof_hex_zeroblob",
        "SELECT TYPEOF(NULL), TYPEOF(1), TYPEOF(1.5), TYPEOF('a'), TYPEOF(X'01'), \
         HEX(X'DEADBEEF'), HEX('AB'), LENGTH(ZEROBLOB(5)), HEX(ZEROBLOB(3));",
    );

    assert_vsqlite_integrity_ok(&mut dp.conn, "expr_scalar_funcs");
    assert_sqlite3_integrity_ok(&dp.sqlite3_path);
}

// ============================================================================
// 5. Views: Lifecycle, Persistence, Interop & Cycle Detection
// ============================================================================

#[test]
fn diff_views_lifecycle_interop_and_cycles() {
    let mut dp = DiffPair::new("views_lifecycle");

    dp.exec_both("CREATE TABLE dept (id INTEGER PRIMARY KEY, name TEXT);");
    dp.exec_both("CREATE TABLE emp (id INTEGER PRIMARY KEY, dept_id INTEGER, name TEXT, sal INTEGER);");
    dp.exec_both("INSERT INTO dept VALUES (1, 'eng'), (2, 'ops');");
    dp.exec_both(
        "INSERT INTO emp VALUES (1, 1, 'alice', 100), (2, 1, 'bob', 150), (3, 2, 'carol', 120);",
    );

    // CREATE VIEW without explicit column list.
    dp.exec_both("CREATE VIEW v_eng AS SELECT id, name, sal FROM emp WHERE dept_id = 1;");
    dp.assert_query_eq("v_eng", "SELECT * FROM v_eng ORDER BY id;");

    // CREATE VIEW IF NOT EXISTS (idempotent).
    dp.exec_both("CREATE VIEW IF NOT EXISTS v_eng AS SELECT 1;");
    dp.assert_query_eq("v_eng_unchanged", "SELECT * FROM v_eng ORDER BY id;");

    // CREATE VIEW without IF NOT EXISTS on existing view must error.
    dp.exec_both_err("dup_view", "CREATE VIEW v_eng AS SELECT 1;");

    // CREATE VIEW with explicit column list.
    dp.exec_both("CREATE VIEW v_emp_named (eid, ename, esal) AS SELECT id, name, sal FROM emp;");
    dp.assert_query_eq(
        "v_emp_named",
        "SELECT eid, ename, esal FROM v_emp_named ORDER BY eid;",
    );

    // Nested view.
    dp.exec_both("CREATE VIEW v_high_eng AS SELECT ename, esal FROM v_emp_named WHERE esal >= 120;");
    dp.assert_query_eq("v_high_eng", "SELECT * FROM v_high_eng ORDER BY esal DESC;");

    // View with GROUP BY.
    dp.exec_both(
        "CREATE VIEW v_dept_sal AS \
         SELECT dept_id, COUNT(*) AS cnt, SUM(sal) AS total_sal FROM emp GROUP BY dept_id;",
    );
    dp.assert_query_eq("v_dept_sal", "SELECT * FROM v_dept_sal ORDER BY dept_id;");

    // View with JOIN.
    dp.exec_both(
        "CREATE VIEW v_emp_dept AS \
         SELECT e.name AS ename, d.name AS dname, e.sal \
         FROM emp e JOIN dept d ON e.dept_id = d.id;",
    );
    dp.assert_query_eq("v_emp_dept", "SELECT * FROM v_emp_dept ORDER BY ename;");

    // View with UNION.
    dp.exec_both(
        "CREATE VIEW v_names AS SELECT name FROM dept UNION SELECT name FROM emp;",
    );
    dp.assert_query_eq("v_names", "SELECT * FROM v_names ORDER BY name;");

    // Persistence across Connection::open reopen.
    dp.reopen_vsqlite();
    dp.assert_query_eq("v_eng_reopen", "SELECT * FROM v_eng ORDER BY id;");
    dp.assert_query_eq("v_high_eng_reopen", "SELECT * FROM v_high_eng ORDER BY esal DESC;");
    dp.assert_query_eq("v_dept_sal_reopen", "SELECT * FROM v_dept_sal ORDER BY dept_id;");
    dp.assert_query_eq("v_emp_dept_reopen", "SELECT * FROM v_emp_dept ORDER BY ename;");
    dp.assert_query_eq("v_names_reopen", "SELECT * FROM v_names ORDER BY name;");

    // Interoperability: /usr/bin/sqlite3 reads views written by vsqlite-sql.
    let vsqlite_v_eng = dp.conn.query("SELECT * FROM v_eng ORDER BY id;").unwrap().rows;
    dp.reopen_vsqlite(); // Checkpoint and close cleanly before invoking external sqlite3
    let c_v_eng = sqlite3_query(&dp.vsqlite_path, "SELECT * FROM v_eng ORDER BY id;");
    assert_rows_eq("interop_vsqlite_to_sqlite3_v_eng", &c_v_eng, &vsqlite_v_eng);
    assert_sqlite3_integrity_ok(&dp.vsqlite_path);
    dp.reopen_vsqlite(); // Refresh WAL handle after external sqlite3 auto-checkpoint

    // Interoperability: vsqlite-sql reads a view created by /usr/bin/sqlite3.
    let interop_dir = TempDir::new("views_c_to_vs");
    let interop_db = interop_dir.db_path("c_created.db");
    sqlite3_exec(
        &interop_db,
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v INTEGER); \
         INSERT INTO t VALUES (1, 10), (2, 20), (3, 30); \
         CREATE VIEW v_big (id, val) AS SELECT id, v FROM t WHERE v >= 20;",
    )
    .expect("sqlite3 failed creating interop db");
    let mut iconn = Connection::open(&interop_db).expect("vsqlite failed opening c db");
    let vs_rows = iconn.query("SELECT id, val FROM v_big ORDER BY id;").unwrap().rows;
    let c_rows = sqlite3_query(&interop_db, "SELECT id, val FROM v_big ORDER BY id;");
    assert_rows_eq("interop_sqlite3_to_vsqlite_v_big", &vs_rows, &c_rows);
    drop(iconn);

    // DROP VIEW [IF EXISTS].
    dp.exec_both("DROP VIEW IF EXISTS v_nonexistent;");
    dp.exec_both_err("drop_missing_view", "DROP VIEW v_nonexistent;");
    dp.exec_both("DROP VIEW v_names;");
    dp.assert_query_both_err("query_dropped_view", "SELECT * FROM v_names;");
    dp.reopen_vsqlite();
    dp.assert_query_both_err("query_dropped_view_reopen", "SELECT * FROM v_names;");

    // Cycle detection: self-referential view.
    dp.conn
        .execute("CREATE VIEW v_self AS SELECT * FROM v_self;")
        .expect("CREATE VIEW v_self should succeed");
    let self_err = dp.conn.query("SELECT * FROM v_self;");
    assert!(
        matches!(self_err, Err(SqlError::Bind(_))),
        "expected Err(SqlError::Bind(_)) for self-referential view, got {self_err:?}"
    );

    // Cycle detection: mutual 2-view cycle.
    dp.conn
        .execute("CREATE VIEW v_cyc_a AS SELECT * FROM v_cyc_b;")
        .expect("CREATE VIEW v_cyc_a should succeed");
    dp.conn
        .execute("CREATE VIEW v_cyc_b AS SELECT * FROM v_cyc_a;")
        .expect("CREATE VIEW v_cyc_b should succeed");
    let cyc_err = dp.conn.query("SELECT * FROM v_cyc_a;");
    assert!(
        matches!(cyc_err, Err(SqlError::Bind(_))),
        "expected Err(SqlError::Bind(_)) for mutual view cycle, got {cyc_err:?}"
    );
}

// ============================================================================
// 6. PRAGMAs & user_version Interoperability
// ============================================================================

#[test]
fn diff_pragmas_and_user_version_interop() {
    let mut dp = DiffPair::new("pragmas_interop");

    dp.exec_both(
        "CREATE TABLE users (id INTEGER PRIMARY KEY, email TEXT NOT NULL, age INTEGER DEFAULT 0);",
    );
    dp.exec_both("CREATE UNIQUE INDEX idx_users_email ON users (email);");
    dp.exec_both("CREATE INDEX idx_users_age ON users (age);");
    dp.exec_both("INSERT INTO users (id, email, age) VALUES (1, 'a@b.c', 30), (2, 'd@e.f', 25);");

    // PRAGMA table_info.
    dp.assert_query_eq("pragma_table_info", "PRAGMA table_info(users);");

    // PRAGMA index_list (compare by index name & unique flag, ordered by name).
    let vs_idx_list = dp.conn.query("PRAGMA index_list(users);").unwrap().rows;
    let c_idx_list = sqlite3_query(&dp.sqlite3_path, "PRAGMA index_list(users);");
    assert_eq!(
        vs_idx_list.len(),
        c_idx_list.len(),
        "PRAGMA index_list row count mismatch: vs={vs_idx_list:?} c={c_idx_list:?}"
    );
    for expected_name in ["idx_users_email", "idx_users_age"] {
        let vs_row = vs_idx_list
            .iter()
            .find(|r| r.get(1) == Some(&Value::Text(expected_name.into())))
            .unwrap_or_else(|| panic!("vsqlite index_list missing {expected_name}: {vs_idx_list:?}"));
        let c_row = c_idx_list
            .iter()
            .find(|r| r.get(1) == Some(&Value::Text(expected_name.into())))
            .unwrap_or_else(|| panic!("sqlite3 index_list missing {expected_name}: {c_idx_list:?}"));
        assert_eq!(vs_row[2], c_row[2], "unique flag mismatch for {expected_name}");
    }

    // PRAGMA index_info.
    dp.assert_query_eq("pragma_index_info_email", "PRAGMA index_info(idx_users_email);");
    dp.assert_query_eq("pragma_index_info_age", "PRAGMA index_info(idx_users_age);");

    // PRAGMA page_size, page_count, freelist_count.
    dp.assert_query_eq("pragma_page_size", "PRAGMA page_size;");
    let pc = dp.conn.query("PRAGMA page_count;").unwrap().rows;
    assert_eq!(pc.len(), 1);
    match pc[0][0] {
        Value::Integer(n) => assert!(n >= 1, "expected page_count >= 1, got {n}"),
        ref other => panic!("expected integer page_count, got {other:?}"),
    }
    let fl = dp.conn.query("PRAGMA freelist_count;").unwrap().rows;
    assert_eq!(fl.len(), 1);
    match fl[0][0] {
        Value::Integer(n) => assert!(n >= 0, "expected freelist_count >= 0, got {n}"),
        ref other => panic!("expected integer freelist_count, got {other:?}"),
    }

    // PRAGMA journal_mode (vsqlite-sql is WAL-first; switch reference DB to WAL to compare).
    dp.exec_both("PRAGMA journal_mode = wal;");
    dp.assert_query_eq("pragma_journal_mode", "PRAGMA journal_mode;");

    // PRAGMA user_version default + set + reopen + /usr/bin/sqlite3 verification.
    dp.assert_query_eq("pragma_user_version_default", "PRAGMA user_version;");
    dp.exec_both("PRAGMA user_version = 12345;");
    dp.assert_query_eq("pragma_user_version_set", "PRAGMA user_version;");

    dp.reopen_vsqlite();
    dp.assert_query_eq("pragma_user_version_reopen", "PRAGMA user_version;");

    let c_uv = sqlite3_query(&dp.vsqlite_path, "PRAGMA user_version;");
    assert_eq!(
        c_uv,
        vec![vec![Value::Integer(12345)]],
        "C sqlite3 did not observe user_version=12345 written by vsqlite"
    );

    // PRAGMA integrity_check.
    assert_vsqlite_integrity_ok(&mut dp.conn, "pragmas_interop");
    assert_sqlite3_integrity_ok(&dp.vsqlite_path);
}

// ============================================================================
// 7. Mini-batch vs Row-by-Row Execution Equivalence
// ============================================================================

#[test]
fn minibatch_vs_row_by_row_equivalence() {
    let dir = TempDir::new("minibatch_equiv");
    let db_path = dir.db_path("mb.db");
    let mut conn = Connection::open(&db_path).expect("failed to open db");

    conn.execute("CREATE TABLE data (id INTEGER PRIMARY KEY, grp INTEGER, val INTEGER, tag TEXT);")
        .expect("create table failed");

    conn.execute("BEGIN;").expect("begin failed");
    for i in 1..=350i64 {
        let grp_sql = if i % 17 == 0 {
            "NULL".to_string()
        } else {
            (i % 10).to_string()
        };
        let val_sql = if i % 11 == 0 {
            "NULL".to_string()
        } else {
            ((i * 37) % 100 - 20).to_string()
        };
        let tag_sql = if i % 13 == 0 {
            "NULL".to_string()
        } else {
            format!("'t{}'", i % 5)
        };
        conn.execute(&format!(
            "INSERT INTO data (id, grp, val, tag) VALUES ({i}, {grp_sql}, {val_sql}, {tag_sql});"
        ))
        .expect("insert failed");
    }
    conn.execute("COMMIT;").expect("commit failed");

    let queries = [
        ("full_scan", "SELECT id, grp, val, tag FROM data ORDER BY id;"),
        (
            "filtered_scan",
            "SELECT id, grp, val, tag FROM data WHERE val IS NOT NULL AND val >= 10 ORDER BY id;",
        ),
        (
            "ungrouped_aggs",
            "SELECT COUNT(*), COUNT(val), COUNT(DISTINCT grp), SUM(val), TOTAL(val), AVG(val), MIN(val), MAX(val) FROM data;",
        ),
        (
            "grouped_having_order_limit",
            "SELECT grp, COUNT(*) AS cnt, SUM(val) AS s, TOTAL(val) AS tot, AVG(val) AS av \
             FROM data GROUP BY grp HAVING COUNT(*) >= 10 ORDER BY grp ASC LIMIT 8;",
        ),
    ];

    for (label, sql) in queries {
        let rbr = conn
            .query_row_by_row(sql)
            .unwrap_or_else(|e| panic!("query_row_by_row failed for [{label}]: {e}"));
        for bsz in [1usize, 64, 128, 256] {
            let mb = conn
                .query_batched(sql, bsz)
                .unwrap_or_else(|e| panic!("query_batched(bsz={bsz}) failed for [{label}]: {e}"));
            assert_eq!(
                mb.columns, rbr.columns,
                "columns mismatch for [{label}] bsz={bsz}"
            );
            assert_eq!(
                mb.rows, rbr.rows,
                "rows mismatch for [{label}] bsz={bsz}"
            );
        }
    }
}
