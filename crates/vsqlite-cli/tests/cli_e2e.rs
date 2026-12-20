use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let pid = std::process::id();
        let seq = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("vsqlite-cli-{prefix}-{pid}-{nanos}-{seq}"));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn vsqlite(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_vsqlite"))
        .args(args)
        .output()
        .expect("failed to execute vsqlite binary")
}

/// Uses local `sqlite3` to create a WAL-mode database and snapshots both `.db`
/// and `.db-wal` before `sqlite3` closes and auto-checkpoints the WAL away.
fn create_sqlite3_wal_fixture(dir: &Path) -> (PathBuf, PathBuf) {
    let live_db = dir.join("live.db");
    let live_wal = dir.join("live.db-wal");
    let snap_db = dir.join("sample.db");
    let snap_wal = dir.join("sample.db-wal");

    let sql = format!(
        "\
PRAGMA page_size = 4096;
PRAGMA journal_mode = WAL;
PRAGMA wal_autocheckpoint = 0;
PRAGMA user_version = 42;
PRAGMA application_id = 12345;
CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT NOT NULL);
INSERT INTO items(name) VALUES ('alpha'), ('beta'), ('gamma');
PRAGMA wal_checkpoint(TRUNCATE);
INSERT INTO items(name) VALUES ('delta'), ('epsilon');
.shell cp '{live_db}' '{snap_db}'
.shell cp '{live_wal}' '{snap_wal}'
",
        live_db = live_db.display(),
        snap_db = snap_db.display(),
        live_wal = live_wal.display(),
        snap_wal = snap_wal.display(),
    );

    let mut child = Command::new("sqlite3")
        .arg(&live_db)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("sqlite3 binary must be installed for CLI e2e tests");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(sql.as_bytes())
        .expect("failed to write SQL script to sqlite3 stdin");
    let output = child.wait_with_output().expect("failed to wait on sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(snap_db.exists(), "snapshot db missing");
    assert!(snap_wal.exists(), "snapshot wal missing");
    assert!(
        fs::metadata(&snap_wal).unwrap().len() > 32,
        "snapshot wal should contain frames"
    );

    (snap_db, snap_wal)
}

#[test]
fn help_and_version_succeed() {
    let help = vsqlite(&["--help"]);
    assert!(help.status.success());
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(stdout.contains("vsqlite inspect <path.db>"));
    assert!(stdout.contains("vsqlite recover <path.db>"));
    assert!(stdout.contains("vsqlite checkpoint <path.db> [--mode full|passive]"));
    assert!(stdout.contains("vsqlite page <path.db> <page_no>"));
    assert!(stdout.contains("vsqlite tables <path.db>"));
    assert!(stdout.contains("vsqlite scan <path.db> <table> [--limit N]"));
    assert!(stdout.contains("vsqlite get <path.db> <table> <rowid>"));
    assert!(stdout.contains("vsqlite varint encode <u64>"));
    assert!(stdout.contains("vsqlite varint decode <hex>"));
    assert!(stdout.contains("vsqlite record decode <hex>"));

    let ver = vsqlite(&["--version"]);
    assert!(ver.status.success());
    let vout = String::from_utf8_lossy(&ver.stdout);
    assert_eq!(vout.trim(), "vsqlite 0.3.0");
}

#[test]
fn inspect_real_sqlite3_wal_db_and_detect_torn_frame() {
    let dir = TempDir::new("inspect");
    let (db_path, wal_path) = create_sqlite3_wal_fixture(dir.path());

    let out = vsqlite(&["inspect", db_path.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Page size:              4096 bytes"));
    assert!(stdout.contains("Format write version:   2 (WAL)"));
    assert!(stdout.contains("Format read version:    2 (WAL)"));
    assert!(stdout.contains("Text encoding:          1 (UTF-8)"));
    assert!(stdout.contains("User version:           42"));
    assert!(stdout.contains("WAL:"));
    assert!(stdout.contains("Format version:         3007000"));
    assert!(stdout.contains("Torn/invalid frame:     NO"));

    // Append partial trailing bytes to simulate a torn WAL write.
    let mut wal_file = OpenOptions::new().append(true).open(&wal_path).unwrap();
    wal_file.write_all(&[0xde, 0xad, 0xbe, 0xef, 0x01]).unwrap();
    drop(wal_file);

    let out_torn = vsqlite(&["inspect", db_path.to_str().unwrap()]);
    assert!(out_torn.status.success());
    let stdout_torn = String::from_utf8_lossy(&out_torn.stdout);
    assert!(stdout_torn.contains("Torn/invalid frame:     YES (5 trailing partial bytes)"));
}

#[test]
fn page_dumps_header_and_btree_metadata() {
    let dir = TempDir::new("page");
    let (db_path, _) = create_sqlite3_wal_fixture(dir.path());

    let out = vsqlite(&["page", db_path.to_str().unwrap(), "1", "--bytes", "128"]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Page: 1"));
    assert!(stdout.contains("Page size:              4096 bytes"));
    assert!(stdout.contains("Showing bytes:          0..128"));
    assert!(stdout.contains("SQLite format 3."));
    assert!(stdout.contains("0x0d (Table Leaf, header offset 100)"));

    let out2 = vsqlite(&["page", db_path.to_str().unwrap(), "1", "--hex", "--bytes", "32"]);
    assert!(out2.status.success());
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    assert!(stdout2.contains("Showing bytes:          0..32"));
    assert!(stdout2.contains("00000000  53 51 4c 69 74 65 20 66  6f 72 6d 61 74 20 33 00"));
}

#[test]
fn varint_encode_and_decode_roundtrip() {
    let enc = vsqlite(&["varint", "encode", "300"]);
    assert!(enc.status.success());
    let enc_out = String::from_utf8_lossy(&enc.stdout);
    assert!(enc_out.contains("value: 300"));
    assert!(enc_out.contains("len:   2 bytes"));
    assert!(enc_out.contains("hex:   82 2c"));

    let dec = vsqlite(&["varint", "decode", "0x82 2c"]);
    assert!(dec.status.success());
    let dec_out = String::from_utf8_lossy(&dec.stdout);
    assert!(dec_out.contains("value:      300"));
    assert!(dec_out.contains("bytes_read: 2"));

    let enc_max = vsqlite(&["varint", "encode", "18446744073709551615"]);
    assert!(enc_max.status.success());
    let max_out = String::from_utf8_lossy(&enc_max.stdout);
    assert!(max_out.contains("len:   9 bytes"));
    assert!(max_out.contains("ff ff ff ff ff ff ff ff ff"));

    let dec_max = vsqlite(&["varint", "decode", "ff:ff:ff:ff:ff:ff:ff:ff:ff"]);
    assert!(dec_max.status.success());
    assert!(String::from_utf8_lossy(&dec_max.stdout).contains("value:      18446744073709551615"));
}

#[test]
fn recover_real_sqlite3_wal_and_ignore_torn_trailing_bytes() {
    let dir = TempDir::new("recover");
    let (db_path, wal_path) = create_sqlite3_wal_fixture(dir.path());

    let out = vsqlite(&["recover", db_path.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("DB page size:           4096 bytes"));
    assert!(stdout.contains("Salts:                  salt1=0x"));
    assert!(stdout.contains("salt2=0x"));
    assert!(stdout.contains("mx_frame:               "));
    assert!(!stdout.contains("mx_frame:               0\n"));
    assert!(stdout.contains("Committed mappings:     "));
    assert!(stdout.contains("Page 2 -> frame "));
    assert!(stdout.contains("Trailing ignored:       NO"));

    // Append partial trailing bytes to simulate a torn WAL write.
    let mut wal_file = OpenOptions::new().append(true).open(&wal_path).unwrap();
    wal_file.write_all(&[0xde, 0xad, 0xbe, 0xef, 0x01]).unwrap();
    drop(wal_file);

    let out_torn = vsqlite(&["recover", db_path.to_str().unwrap()]);
    assert!(out_torn.status.success());
    let stdout_torn = String::from_utf8_lossy(&out_torn.stdout);
    assert!(stdout_torn.contains("Trailing ignored:       YES (5 trailing torn/stale bytes)"));
    assert!(stdout_torn.contains("Page 2 -> frame "));
}

#[test]
fn page_reads_wal_first_then_main_db_after_checkpoint() {
    let dir = TempDir::new("wal_first_page");
    let (db_path, _) = create_sqlite3_wal_fixture(dir.path());

    // In the fixture, INSERT INTO items VALUES ('delta'), ('epsilon') modifies table leaf page 2 in the WAL.
    let wal_page = vsqlite(&["page", db_path.to_str().unwrap(), "2", "--bytes", "256"]);
    assert!(
        wal_page.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&wal_page.stderr)
    );
    let wal_out = String::from_utf8_lossy(&wal_page.stdout);
    assert!(wal_out.contains("Page: 2"));
    assert!(wal_out.contains("Source:                 wal frame "));
    assert!(wal_out.contains("0x0d (Table Leaf, header offset 0)"));

    // Checkpoint the WAL (default mode: full).
    let ckpt = vsqlite(&["checkpoint", db_path.to_str().unwrap()]);
    assert!(
        ckpt.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&ckpt.stderr)
    );
    let ckpt_out = String::from_utf8_lossy(&ckpt.stdout);
    assert!(ckpt_out.contains("Mode:                   full"));
    assert!(ckpt_out.contains("Frames copied:          "));
    assert!(ckpt_out.contains("Pages written:          "));
    assert!(ckpt_out.contains("New salt1:              0x"));
    assert!(ckpt_out.contains("New checkpoint seq:     "));

    // After checkpoint, page 2 is served from main db (WAL frames invalidated by salt1 bump).
    let main_page = vsqlite(&["page", db_path.to_str().unwrap(), "2", "--bytes", "256"]);
    assert!(main_page.status.success());
    let main_out = String::from_utf8_lossy(&main_page.stdout);
    assert!(main_out.contains("Source:                 main db"));
}

#[test]
fn checkpoint_full_and_passive_preserve_sqlite3_integrity() {
    for mode in ["full", "passive"] {
        let dir = TempDir::new(&format!("ckpt-{mode}"));
        let (db_path, _) = create_sqlite3_wal_fixture(dir.path());

        let ckpt = vsqlite(&["checkpoint", db_path.to_str().unwrap(), "--mode", mode]);
        assert!(
            ckpt.status.success(),
            "mode={mode} stderr: {}",
            String::from_utf8_lossy(&ckpt.stderr)
        );
        let ckpt_out = String::from_utf8_lossy(&ckpt.stdout);
        assert!(ckpt_out.contains(&format!("Mode:                   {mode}")));
        assert!(!ckpt_out.contains("Frames copied:          0 / 0"));
        assert!(!ckpt_out.contains("Pages written:          0\n"));

        // Recovering after checkpoint must report mx_frame == 0.
        let rec = vsqlite(&["recover", db_path.to_str().unwrap()]);
        assert!(rec.status.success());
        let rec_out = String::from_utf8_lossy(&rec.stdout);
        assert!(rec_out.contains("mx_frame:               0"));
        assert!(rec_out.contains("Committed mappings:     0"));

        // Verify with real sqlite3 that DB integrity is ok and all 5 rows are readable.
        let integrity = Command::new("sqlite3")
            .arg(&db_path)
            .arg("PRAGMA integrity_check;")
            .output()
            .expect("sqlite3 failed");
        assert!(integrity.status.success());
        assert_eq!(String::from_utf8_lossy(&integrity.stdout).trim(), "ok");

        let rows = Command::new("sqlite3")
            .arg(&db_path)
            .arg("SELECT name FROM items ORDER BY id;")
            .output()
            .expect("sqlite3 failed");
        assert!(rows.status.success());
        let rows_out = String::from_utf8_lossy(&rows.stdout);
        let lines: Vec<&str> = rows_out.lines().collect();
        assert_eq!(lines, vec!["alpha", "beta", "gamma", "delta", "epsilon"]);
    }
}

#[test]
fn record_decode_prints_types_and_values() {
    // Header: 0x06 bytes = [0x06, 0x00 (NULL), 0x01 (i8), 0x07 (f64), 0x10 (blob len 2), 0x17 (text len 5)]
    // Body: [0x2a (42), 0x40 0x09 0x21 0xfb 0x54 0x44 0x2d 0x18 (pi), 0xde 0xad, "hello"]
    let hex = "06 00 01 07 10 17 2a 40 09 21 fb 54 44 2d 18 de ad 68 65 6c 6c 6f";
    let out = vsqlite(&["record", "decode", hex]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("columns: 5"));
    assert!(stdout.contains("[0] NULL"));
    assert!(stdout.contains("[1] INTEGER 42"));
    assert!(stdout.contains("[2] REAL 3.141592653589793 (0x400921fb54442d18)"));
    assert!(stdout.contains("[3] BLOB (2 bytes): de ad"));
    assert!(stdout.contains("[4] TEXT (5 bytes): \"hello\""));
}

#[test]
fn errors_return_nonzero_exit_code() {
    let dir = TempDir::new("errors");
    let missing = dir.path().join("does-not-exist.db");
    assert!(!vsqlite(&["inspect", missing.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["recover", missing.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["checkpoint", missing.to_str().unwrap()]).status.success());

    let corrupt = dir.path().join("corrupt.db");
    fs::write(&corrupt, vec![0u8; 256]).unwrap();
    assert!(!vsqlite(&["inspect", corrupt.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["recover", corrupt.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["checkpoint", corrupt.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["page", corrupt.to_str().unwrap(), "1"]).status.success());

    let (valid_db, _) = create_sqlite3_wal_fixture(dir.path());
    assert!(!vsqlite(&["page", valid_db.to_str().unwrap(), "0"]).status.success());
    assert!(!vsqlite(&["page", valid_db.to_str().unwrap(), "999"]).status.success());
    assert!(!vsqlite(&["tables", missing.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["tables", corrupt.to_str().unwrap()]).status.success());
    assert!(!vsqlite(&["scan", valid_db.to_str().unwrap(), "no_such_table"]).status.success());
    assert!(!vsqlite(&["scan", valid_db.to_str().unwrap(), "items", "--limit", "abc"]).status.success());
    assert!(!vsqlite(&["scan", valid_db.to_str().unwrap(), "items", "--bogus"]).status.success());
    assert!(!vsqlite(&["get", valid_db.to_str().unwrap(), "no_such_table", "1"]).status.success());
    assert!(!vsqlite(&["get", valid_db.to_str().unwrap(), "items", "not-an-int"]).status.success());
    assert!(!vsqlite(&["get", valid_db.to_str().unwrap(), "items", "999"]).status.success());
    assert!(
        !vsqlite(&["checkpoint", valid_db.to_str().unwrap(), "--mode", "bogus"])
            .status
            .success()
    );

    assert!(!vsqlite(&["varint", "encode", "not-a-number"]).status.success());
    assert!(!vsqlite(&["varint", "decode", "81"]).status.success());
    assert!(!vsqlite(&["varint", "decode", "zz"]).status.success());
    assert!(!vsqlite(&["record", "decode", "02 0a"]).status.success());
    assert!(!vsqlite(&["record", "decode", "zz"]).status.success());
    assert!(!vsqlite(&["bogus"]).status.success());
}

/// Creates a richer WAL-mode fixture with a table, secondary index, view, and
/// uncheckpointed WAL rows (plus a new table/row committed only in WAL).
fn create_rich_wal_catalog_fixture(dir: &Path) -> (PathBuf, PathBuf) {
    let live_db = dir.join("rich_live.db");
    let live_wal = dir.join("rich_live.db-wal");
    let snap_db = dir.join("rich.db");
    let snap_wal = dir.join("rich.db-wal");

    let sql = format!(
        "\
PRAGMA page_size = 4096;
PRAGMA journal_mode = WAL;
PRAGMA wal_autocheckpoint = 0;
CREATE TABLE users(id INTEGER PRIMARY KEY, name TEXT NOT NULL, score REAL);
CREATE INDEX idx_users_name ON users(name);
CREATE VIEW user_names AS SELECT name FROM users;
INSERT INTO users(name, score) VALUES ('alice', 9.5), ('bob', 7.25);
PRAGMA wal_checkpoint(TRUNCATE);
INSERT INTO users(name, score) VALUES ('carol', 8.0), ('dave', 6.5);
CREATE TABLE notes(id INTEGER PRIMARY KEY, body TEXT);
INSERT INTO notes(body) VALUES ('wal-only-note');
.shell cp '{live_db}' '{snap_db}'
.shell cp '{live_wal}' '{snap_wal}'
",
        live_db = live_db.display(),
        snap_db = snap_db.display(),
        live_wal = live_wal.display(),
        snap_wal = snap_wal.display(),
    );

    let mut child = Command::new("sqlite3")
        .arg(&live_db)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("sqlite3 binary must be installed for CLI e2e tests");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(sql.as_bytes())
        .expect("failed to write SQL script to sqlite3 stdin");
    let output = child.wait_with_output().expect("failed to wait on sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(snap_db.exists(), "rich snapshot db missing");
    assert!(snap_wal.exists(), "rich snapshot wal missing");
    (snap_db, snap_wal)
}

#[test]
fn tables_lists_tables_indexes_views_including_wal_changes() {
    let dir = TempDir::new("tables");
    let (db_path, _) = create_rich_wal_catalog_fixture(dir.path());

    let out = vsqlite(&["tables", db_path.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("TYPE"));
    assert!(stdout.contains("NAME"));
    assert!(stdout.contains("ROOTPAGE"));
    assert!(stdout.contains("SQL"));
    assert!(stdout.contains("table"));
    assert!(stdout.contains("users"));
    assert!(stdout.contains("CREATE TABLE users("));
    assert!(stdout.contains("index"));
    assert!(stdout.contains("idx_users_name"));
    assert!(stdout.contains("CREATE INDEX idx_users_name"));
    assert!(stdout.contains("view"));
    assert!(stdout.contains("user_names"));
    assert!(stdout.contains("CREATE VIEW user_names"));
    // Newly created table present only in uncheckpointed WAL must be visible.
    assert!(stdout.contains("notes"));
    assert!(stdout.contains("CREATE TABLE notes("));
}

#[test]
fn scan_reads_wal_and_main_rows_and_respects_limit() {
    let dir = TempDir::new("scan");
    let (db_path, _) = create_rich_wal_catalog_fixture(dir.path());

    let out = vsqlite(&["scan", db_path.to_str().unwrap(), "users"]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("rowid"));
    assert!(stdout.contains("name"));
    assert!(stdout.contains("score"));
    assert!(stdout.contains("alice"));
    assert!(stdout.contains("bob"));
    // Uncheckpointed WAL rows must appear.
    assert!(stdout.contains("carol"));
    assert!(stdout.contains("dave"));
    assert!(stdout.contains("(4 rows)"));

    let limited = vsqlite(&["scan", db_path.to_str().unwrap(), "users", "--limit", "2"]);
    assert!(
        limited.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&limited.stderr)
    );
    let lout = String::from_utf8_lossy(&limited.stdout);
    assert!(lout.contains("alice"));
    assert!(lout.contains("bob"));
    assert!(!lout.contains("carol"));
    assert!(!lout.contains("dave"));
    assert!(lout.contains("(2 of 4 rows shown, limited to 2)"));

    // WAL-only table scan must succeed too.
    let notes_out = vsqlite(&["scan", db_path.to_str().unwrap(), "notes"]);
    assert!(
        notes_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&notes_out.stderr)
    );
    let nout = String::from_utf8_lossy(&notes_out.stdout);
    assert!(nout.contains("wal-only-note"));
    assert!(nout.contains("(1 row)"));
}

#[test]
fn get_point_lookup_reads_wal_row_and_errors_on_missing() {
    let dir = TempDir::new("get");
    let (db_path, _) = create_rich_wal_catalog_fixture(dir.path());

    // Row 4 ('dave') exists only in uncheckpointed WAL.
    let out = vsqlite(&["get", db_path.to_str().unwrap(), "users", "4"]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Table: users (rowid 4)"));
    assert!(stdout.contains("id: INTEGER 4"));
    assert!(stdout.contains("name: TEXT \"dave\""));
    assert!(stdout.contains("score: REAL 6.5"));

    // Missing rowid returns non-zero exit code with clear message.
    let missing = vsqlite(&["get", db_path.to_str().unwrap(), "users", "999"]);
    assert!(!missing.status.success());
    let stderr = String::from_utf8_lossy(&missing.stderr);
    assert!(stderr.contains("row 999 not found in table 'users'"));
}
