use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite_cli_e2e_{prefix}_{pid}_{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn db_path(&self, name: &str) -> PathBuf {
        self.path.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn vsqlite_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vsqlite")
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(vsqlite_bin())
        .args(args)
        .output()
        .expect("run vsqlite binary")
}

fn run_cli_stdin(args: &[&str], stdin_data: &str) -> Output {
    let mut child = Command::new(vsqlite_bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn vsqlite binary");

    child
        .stdin
        .as_mut()
        .expect("open stdin")
        .write_all(stdin_data.as_bytes())
        .expect("write stdin");

    child.wait_with_output().expect("wait for vsqlite binary")
}

#[test]
fn version_is_0_4_0() {
    let out = run_cli(&["--version"]);
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.trim() == "vsqlite 0.4.0",
        "unexpected version output: {stdout:?}"
    );
}

#[test]
fn batch_sql_and_shorthand_work() {
    let dir = TempDir::new("batch");
    let db = dir.db_path("batch.db");
    let db_str = db.to_str().unwrap();

    // Explicit `vsqlite sql <path.db> -c ...`
    let out = run_cli(&[
        "sql",
        db_str,
        "-c",
        "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT); \
         INSERT INTO items VALUES (1, 'alpha'); \
         INSERT INTO items VALUES (2, 'beta;gamma'); \
         SELECT id, name FROM items ORDER BY id;",
    ]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("id"), "missing header: {stdout}");
    assert!(stdout.contains("name"), "missing header: {stdout}");
    assert!(stdout.contains("alpha"), "missing row 1: {stdout}");
    assert!(stdout.contains("beta;gamma"), "missing row 2 with semicolon: {stdout}");

    // Shorthand `vsqlite <path.db> --mode csv --headers off -c ...`
    let out2 = run_cli(&[
        db_str,
        "--mode",
        "csv",
        "--headers",
        "off",
        "-c",
        "SELECT id, name FROM items ORDER BY id;",
    ]);
    assert!(
        out2.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    assert_eq!(stdout2, "1,alpha\n2,beta;gamma\n");

    // Existing subcommands (`tables`, `inspect`) work on the DB created by `vsqlite sql`
    let tables_out = run_cli(&["tables", db_str]);
    assert!(
        tables_out.status.success(),
        "tables stderr: {}",
        String::from_utf8_lossy(&tables_out.stderr)
    );
    let tables_stdout = String::from_utf8_lossy(&tables_out.stdout);
    assert!(tables_stdout.contains("items"), "tables output: {tables_stdout}");

    let inspect_out = run_cli(&["inspect", db_str]);
    assert!(
        inspect_out.status.success(),
        "inspect stderr: {}",
        String::from_utf8_lossy(&inspect_out.stderr)
    );
    let inspect_stdout = String::from_utf8_lossy(&inspect_out.stdout);
    assert!(
        inspect_stdout.contains("Page size:"),
        "inspect output: {inspect_stdout}"
    );
}

#[test]
fn batch_sql_error_returns_nonzero() {
    let dir = TempDir::new("batch_err");
    let db = dir.db_path("err.db");
    let db_str = db.to_str().unwrap();

    let out = run_cli(&["sql", db_str, "-c", "SELECT * FROM nonexistent_table;"]);
    assert!(!out.status.success(), "expected non-zero exit code");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error:"), "expected error on stderr: {stderr}");
}

#[test]
fn piped_repl_multiline_and_dot_commands() {
    let dir = TempDir::new("repl");
    let db = dir.db_path("repl.db");
    let db_str = db.to_str().unwrap();

    let script = "\
-- create table across multiple lines
CREATE TABLE users (
    id INTEGER PRIMARY KEY,
    name TEXT
);
CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT);
INSERT INTO users VALUES (1, 'Alice');
INSERT INTO users VALUES (2, 'Bob, \"Jr\"');
.tables
.schema users
.mode table
.headers on
SELECT id, name FROM users ORDER BY id;
.mode list
.headers off
SELECT id, name FROM users ORDER BY id;
.mode csv
.headers on
SELECT id, name FROM users ORDER BY id;
.help
.quit
";

    let out = run_cli_stdin(&[db_str], script);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let stdout = String::from_utf8_lossy(&out.stdout);
    // Piped mode should not emit interactive prompts
    assert!(!stdout.contains("vsqlite> "), "unexpected prompt in piped mode: {stdout}");

    // .tables (sorted alphabetically)
    assert!(
        stdout.contains("notes\nusers\n"),
        "expected sorted .tables output in:\n{stdout}"
    );

    // .schema users
    assert!(
        stdout.contains("CREATE TABLE users"),
        "expected .schema users output in:\n{stdout}"
    );

    // .mode table with headers on
    assert!(
        stdout.contains("id | name"),
        "expected table header in:\n{stdout}"
    );
    assert!(
        stdout.contains("--+"),
        "expected table separator in:\n{stdout}"
    );

    // .mode list with headers off
    assert!(
        stdout.contains("1|Alice\n"),
        "expected list row 1 in:\n{stdout}"
    );

    // .mode csv with headers on and RFC 4180 escaping
    assert!(
        stdout.contains("id,name\n1,Alice\n2,\"Bob, \"\"Jr\"\"\"\n"),
        "expected RFC 4180 CSV output in:\n{stdout}"
    );

    // .help
    assert!(
        stdout.contains(".quit | .exit"),
        "expected .help output in:\n{stdout}"
    );
}
