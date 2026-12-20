//! Automated SQL Logic Test (`.test`) differential runner comparing `vsqlite-sql`
//! directly against host `/usr/bin/sqlite3` across a multi-thousand-query SLT corpus.
//!
//! Supported standard sqllogictest directives:
//! - `# ...` comments
//! - `statement ok`
//! - `statement error`
//! - `query <types> [nosort|rowsort|valuesort]` (with optional `----` expected block)
//! - `halt`

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use vsqlite_sql::{compare_value, Connection, ExecResult, Value};

const SQLITE3_BIN: &str = "/usr/bin/sqlite3";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SortMode {
    None,
    Rows,
    Values,
}

#[derive(Debug, Clone)]
enum SltDirective {
    StatementOk {
        line: usize,
        sql: String,
    },
    StatementError {
        line: usize,
        sql: String,
    },
    Query {
        line: usize,
        types: String,
        sort: SortMode,
        sql: String,
        expected: Option<Vec<String>>,
    },
}

/// Parses a standard SQLite sqllogictest (`.test`) file into directives.
fn parse_slt(input: &str, file_name: &str) -> Vec<SltDirective> {
    let lines: Vec<&str> = input.lines().collect();
    let mut i = 0;
    let mut directives = Vec::new();

    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            i += 1;
            continue;
        }
        if trimmed == "halt" {
            break;
        }

        let start_line = i + 1;
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        match parts.as_slice() {
            ["statement", "ok"] => {
                i += 1;
                let sql = collect_until_blank(&lines, &mut i);
                assert!(
                    !sql.is_empty(),
                    "{file_name}:{start_line}: empty `statement ok` block"
                );
                directives.push(SltDirective::StatementOk {
                    line: start_line,
                    sql,
                });
            }
            ["statement", "error"] => {
                i += 1;
                let sql = collect_until_blank(&lines, &mut i);
                assert!(
                    !sql.is_empty(),
                    "{file_name}:{start_line}: empty `statement error` block"
                );
                directives.push(SltDirective::StatementError {
                    line: start_line,
                    sql,
                });
            }
            ["query", types] | ["query", types, _] | ["query", types, _, _] => {
                let sort = match parts.get(2).copied() {
                    None | Some("nosort") => SortMode::None,
                    Some("rowsort") => SortMode::Rows,
                    Some("valuesort") => SortMode::Values,
                    Some(other) => {
                        panic!("{file_name}:{start_line}: unsupported sort mode `{other}`")
                    }
                };
                let types = (*types).to_string();
                i += 1;
                let mut sql_lines = Vec::new();
                let mut expected: Option<Vec<String>> = None;
                while i < lines.len() {
                    let l = lines[i];
                    if l.trim().is_empty() {
                        i += 1;
                        break;
                    }
                    if l.trim() == "----" {
                        i += 1;
                        let mut exp = Vec::new();
                        while i < lines.len() && !lines[i].trim().is_empty() {
                            exp.push(lines[i].to_string());
                            i += 1;
                        }
                        expected = Some(exp);
                        break;
                    }
                    sql_lines.push(l);
                    i += 1;
                }
                let sql = sql_lines.join("\n").trim().to_string();
                assert!(
                    !sql.is_empty(),
                    "{file_name}:{start_line}: empty `query` block"
                );
                directives.push(SltDirective::Query {
                    line: start_line,
                    types,
                    sort,
                    sql,
                    expected,
                });
            }
            _ => {
                panic!(
                    "{file_name}:{start_line}: unrecognized SLT directive: `{}`",
                    lines[i]
                );
            }
        }
    }

    directives
}

fn collect_until_blank(lines: &[&str], i: &mut usize) -> String {
    let mut buf = Vec::new();
    while *i < lines.len() {
        let l = lines[*i];
        if l.trim().is_empty() {
            *i += 1;
            break;
        }
        buf.push(l);
        *i += 1;
    }
    buf.join("\n").trim().to_string()
}

fn ensure_semicolon(sql: &str) -> String {
    let trimmed = sql.trim_end();
    if trimmed.ends_with(';') {
        trimmed.to_string()
    } else {
        format!("{trimmed};")
    }
}

/// Executes all directives in a single persistent `/usr/bin/sqlite3 :memory:` session
/// (merging stdout+stderr via `2>&1` and delimiting every directive with unique markers),
/// preserving transaction state across directives while running in milliseconds.
fn run_sqlite3_batch(directives: &[SltDirective]) -> Vec<String> {
    let mut script = String::with_capacity(directives.len() * 96);
    script.push_str(".mode quote\n");
    for (idx, dir) in directives.iter().enumerate() {
        let sql = match dir {
            SltDirective::StatementOk { sql, .. }
            | SltDirective::StatementError { sql, .. }
            | SltDirective::Query { sql, .. } => sql,
        };
        script.push_str(&format!(".print __SLT_START_{idx}__\n"));
        script.push_str(&ensure_semicolon(sql));
        script.push('\n');
        script.push_str(&format!(".print __SLT_END_{idx}__\n"));
    }

    let mut child = Command::new("sh")
        .arg("-c")
        .arg(format!("{SQLITE3_BIN} :memory: 2>&1"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn /usr/bin/sqlite3 via sh");

    {
        let mut stdin = child.stdin.take().expect("sqlite3 stdin unavailable");
        stdin
            .write_all(script.as_bytes())
            .expect("failed to write SLT batch script to sqlite3 stdin");
    }

    let output = child
        .wait_with_output()
        .expect("failed to wait for sqlite3 batch process");
    let combined = String::from_utf8_lossy(&output.stdout).into_owned();

    let mut sections = Vec::with_capacity(directives.len());
    let mut search_from = 0usize;
    for idx in 0..directives.len() {
        let start_marker = format!("__SLT_START_{idx}__\n");
        let end_marker = format!("__SLT_END_{idx}__");
        let s_rel = combined[search_from..]
            .find(&start_marker)
            .unwrap_or_else(|| {
                panic!(
                    "missing sqlite3 start marker for directive #{idx}; tail:\n{}",
                    &combined[search_from.min(combined.len())..]
                )
            });
        let content_start = search_from + s_rel + start_marker.len();
        let e_rel = combined[content_start..]
            .find(&end_marker)
            .unwrap_or_else(|| {
                panic!(
                    "missing sqlite3 end marker for directive #{idx}; tail:\n{}",
                    &combined[content_start.min(combined.len())..]
                )
            });
        let content_end = content_start + e_rel;
        sections.push(combined[content_start..content_end].to_string());
        search_from = content_end + end_marker.len();
    }

    sections
}

fn is_sqlite3_error_output(section: &str) -> bool {
    let t = section.trim();
    t.starts_with("Parse error")
        || t.starts_with("Runtime error")
        || t.starts_with("Error:")
        || t.contains("Parse error near")
        || t.contains("Runtime error near")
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
            if pos >= len {
                break;
            }
            let val = parse_quote_field(input, &mut pos);
            row.push(val);
            if pos < len && bytes[pos] == b',' {
                pos += 1;
                continue;
            }
            if pos < len && bytes[pos] == b'\r' {
                pos += 1;
            }
            if pos < len && bytes[pos] == b'\n' {
                pos += 1;
            }
            break;
        }
        rows.push(row);
    }

    rows
}

fn parse_quote_field(input: &str, pos: &mut usize) -> Value {
    let bytes = input.as_bytes();
    let len = bytes.len();
    assert!(*pos < len, "unexpected EOF while parsing .mode quote field");

    if bytes[*pos] == b'\'' {
        *pos += 1;
        let mut s = String::new();
        while *pos < len {
            let ch = input[*pos..].chars().next().expect("valid utf-8");
            if ch == '\'' {
                *pos += 1;
                if *pos < len && bytes[*pos] == b'\'' {
                    s.push('\'');
                    *pos += 1;
                } else {
                    break;
                }
            } else {
                s.push(ch);
                *pos += ch.len_utf8();
            }
        }
        return Value::Text(s);
    }

    if (*pos + 1 < len) && (bytes[*pos] == b'X' || bytes[*pos] == b'x') && bytes[*pos + 1] == b'\''
    {
        *pos += 2;
        let start = *pos;
        while *pos < len && bytes[*pos] != b'\'' {
            *pos += 1;
        }
        let hex = &input[start..*pos];
        if *pos < len && bytes[*pos] == b'\'' {
            *pos += 1;
        }
        let mut out = Vec::with_capacity(hex.len() / 2);
        let hbytes = hex.as_bytes();
        let mut j = 0;
        while j + 1 < hbytes.len() {
            let hi = hex_nibble(hbytes[j]);
            let lo = hex_nibble(hbytes[j + 1]);
            out.push((hi << 4) | lo);
            j += 2;
        }
        return Value::Blob(out);
    }

    let start = *pos;
    while *pos < len && bytes[*pos] != b',' && bytes[*pos] != b'\n' && bytes[*pos] != b'\r' {
        *pos += 1;
    }
    let token = &input[start..*pos];
    if token == "NULL" {
        Value::Null
    } else if let Ok(i) = token.parse::<i64>() {
        Value::Integer(i)
    } else if let Ok(f) = token.parse::<f64>() {
        Value::from_f64(f)
    } else {
        panic!("unexpected unquoted token in sqlite3 .mode quote output: `{token}`");
    }
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("invalid hex byte: {b}"),
    }
}

fn cmp_row(a: &[Value], b: &[Value]) -> Ordering {
    for (va, vb) in a.iter().zip(b.iter()) {
        let ord = compare_value(va, vb);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

fn values_match(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Integer(x), Value::Integer(y)) => x == y,
        (Value::Real(x), Value::Real(y)) => {
            if x.is_nan() && y.is_nan() {
                true
            } else if x.is_infinite() || y.is_infinite() {
                x == y
            } else {
                let diff = (x - y).abs();
                let scale = x.abs().max(y.abs()).max(1.0);
                diff <= 1e-12 * scale
            }
        }
        (Value::Text(x), Value::Text(y)) => x == y,
        (Value::Blob(x), Value::Blob(y)) => x == y,
        _ => false,
    }
}

fn rows_match(a: &[Vec<Value>], b: &[Vec<Value>]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|(ra, rb)| {
        ra.len() == rb.len() && ra.iter().zip(rb.iter()).all(|(x, y)| values_match(x, y))
    })
}

fn format_slt_value(v: &Value, ty: char) -> String {
    match v {
        Value::Null => "NULL".to_string(),
        Value::Integer(i) => match ty {
            'R' => format!("{:.3}", *i as f64),
            _ => i.to_string(),
        },
        Value::Real(r) => match ty {
            'I' => (*r as i64).to_string(),
            'R' => format!("{r:.3}"),
            _ => format!("{r}"),
        },
        Value::Text(s) => {
            if s.is_empty() {
                "(empty)".to_string()
            } else {
                s.clone()
            }
        }
        Value::Blob(b) => {
            if b.is_empty() {
                "(empty)".to_string()
            } else {
                b.iter().map(|x| format!("{x:02X}")).collect()
            }
        }
    }
}

/// Runs a single `.test` file differentially against `/usr/bin/sqlite3` and returns
/// the number of executed directives.
fn run_slt_file(path: &Path) -> usize {
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("<unknown>");
    let content = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read SLT file {}: {e}", path.display()));
    let directives = parse_slt(&content, file_name);
    let sqlite3_outputs = run_sqlite3_batch(&directives);

    let mut conn = Connection::open_in_memory().expect("open_in_memory failed");

    for (idx, (dir, c_out)) in directives.iter().zip(sqlite3_outputs.iter()).enumerate() {
        match dir {
            SltDirective::StatementOk { line, sql } => {
                assert!(
                    !is_sqlite3_error_output(c_out),
                    "{file_name}:{line} (directive #{idx}): `statement ok` failed in C sqlite3!\nSQL: {sql}\nsqlite3 output: {c_out}"
                );
                let res = conn.execute(sql);
                assert!(
                    res.is_ok(),
                    "{file_name}:{line} (directive #{idx}): `statement ok` failed in vsqlite-sql!\nSQL: {sql}\nerr: {:?}",
                    res.err()
                );
            }
            SltDirective::StatementError { line, sql } => {
                assert!(
                    is_sqlite3_error_output(c_out),
                    "{file_name}:{line} (directive #{idx}): `statement error` unexpectedly succeeded in C sqlite3!\nSQL: {sql}\nsqlite3 output: `{c_out}`"
                );
                let res = conn.execute(sql);
                assert!(
                    res.is_err(),
                    "{file_name}:{line} (directive #{idx}): `statement error` unexpectedly succeeded in vsqlite-sql (C sqlite3 returned `{}`)\nSQL: {sql}\nvsqlite result: {:?}",
                    c_out.trim(),
                    res.ok()
                );
            }
            SltDirective::Query {
                line,
                types,
                sort,
                sql,
                expected,
            } => {
                assert!(
                    !is_sqlite3_error_output(c_out),
                    "{file_name}:{line} (directive #{idx}): `query` failed in C sqlite3!\nSQL: {sql}\nsqlite3 output: {c_out}"
                );
                let mut c_rows = parse_quote_output(c_out);

                let exec_res = conn.execute(sql).unwrap_or_else(|e| {
                    panic!(
                        "{file_name}:{line} (directive #{idx}): `query` failed in vsqlite-sql!\nSQL: {sql}\nerr: {e}"
                    )
                });
                let mut v_rows = match exec_res {
                    ExecResult::Query(qr) => qr.rows,
                    other => panic!(
                        "{file_name}:{line} (directive #{idx}): expected Query result, got {other:?}\nSQL: {sql}"
                    ),
                };

                // Verify column arity matches `<types>` when rows are returned.
                if let Some(first) = v_rows.first() {
                    assert_eq!(
                        first.len(),
                        types.len(),
                        "{file_name}:{line} (directive #{idx}): column count mismatch vs `<types>` `{types}`\nSQL: {sql}"
                    );
                }

                match sort {
                    SortMode::None => {}
                    SortMode::Rows => {
                        v_rows.sort_by(|a, b| cmp_row(a, b));
                        c_rows.sort_by(|a, b| cmp_row(a, b));
                    }
                    SortMode::Values => {
                        let mut v_flat: Vec<Value> = v_rows.iter().flatten().cloned().collect();
                        let mut c_flat: Vec<Value> = c_rows.iter().flatten().cloned().collect();
                        v_flat.sort_by(compare_value);
                        c_flat.sort_by(compare_value);
                        v_rows = vec![v_flat];
                        c_rows = vec![c_flat];
                    }
                }

                assert!(
                    rows_match(&v_rows, &c_rows),
                    "{file_name}:{line} (directive #{idx}): differential mismatch vs /usr/bin/sqlite3!\nSQL: {sql}\nsort: {sort:?}\nvsqlite rows ({}): {v_rows:?}\nsqlite3 rows ({}): {c_rows:?}",
                    v_rows.len(),
                    c_rows.len()
                );

                // If an explicit `----` expected block was provided, verify it as well.
                if let Some(exp_lines) = expected {
                    let type_chars: Vec<char> = types.chars().collect();
                    let mut actual_lines: Vec<String> = Vec::new();
                    for row in &v_rows {
                        for (col_idx, val) in row.iter().enumerate() {
                            let ty = type_chars.get(col_idx).copied().unwrap_or('T');
                            actual_lines.push(format_slt_value(val, ty));
                        }
                    }
                    if *sort == SortMode::Values {
                        actual_lines.sort();
                    }
                    assert_eq!(
                        &actual_lines, exp_lines,
                        "{file_name}:{line} (directive #{idx}): mismatch against explicit `----` expected block\nSQL: {sql}"
                    );
                }
            }
        }
    }

    // Final structural integrity check on the vsqlite-sql database.
    let ic = conn
        .query("PRAGMA integrity_check;")
        .unwrap_or_else(|e| panic!("{file_name}: PRAGMA integrity_check failed: {e}"));
    assert_eq!(
        ic.rows,
        vec![vec![Value::Text("ok".into())]],
        "{file_name}: PRAGMA integrity_check returned {:?}",
        ic.rows
    );

    directives.len()
}

fn slt_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("slt")
}

#[test]
fn slt_select_expr() {
    let count = run_slt_file(&slt_dir().join("select_expr.test"));
    assert!(count >= 300, "expected >= 300 directives, got {count}");
}

#[test]
fn slt_null_3vl_affinity() {
    let count = run_slt_file(&slt_dir().join("null_3vl_affinity.test"));
    assert!(count >= 300, "expected >= 300 directives, got {count}");
}

#[test]
fn slt_joins_subqueries() {
    let count = run_slt_file(&slt_dir().join("joins_subqueries.test"));
    assert!(count >= 250, "expected >= 250 directives, got {count}");
}

#[test]
fn slt_indexes_unique() {
    let count = run_slt_file(&slt_dir().join("indexes_unique.test"));
    assert!(count >= 250, "expected >= 250 directives, got {count}");
}

#[test]
fn slt_aggregates_groupby() {
    let count = run_slt_file(&slt_dir().join("aggregates_groupby.test"));
    assert!(count >= 250, "expected >= 250 directives, got {count}");
}

#[test]
fn slt_views_compound() {
    let count = run_slt_file(&slt_dir().join("views_compound.test"));
    assert!(count >= 200, "expected >= 200 directives, got {count}");
}

#[test]
fn slt_dml_tx_rollback() {
    let count = run_slt_file(&slt_dir().join("dml_tx_rollback.test"));
    assert!(count >= 300, "expected >= 300 directives, got {count}");
}

#[test]
fn slt_corpus_total_count_at_least_2000() {
    let dir = slt_dir();
    let mut total = 0usize;
    let mut files = 0usize;
    for entry in std::fs::read_dir(&dir).expect("failed to read tests/slt directory") {
        let entry = entry.expect("dir entry error");
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) == Some("test") {
            let content = std::fs::read_to_string(&path).expect("read .test");
            let file_name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let dirs = parse_slt(&content, file_name);
            total += dirs.len();
            files += 1;
        }
    }
    assert!(files >= 7, "expected >= 7 .test files, found {files}");
    assert!(
        total >= 2000,
        "expected >= 2,000 total SLT directives across corpus, found {total}"
    );
}
