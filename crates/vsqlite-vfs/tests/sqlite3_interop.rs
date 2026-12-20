use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    checkpoint_full, decode_committed_prefix, recover_wal_file, CheckpointMode, PageNo, Pager,
    WalChecksumEndian, WalWriter,
};
use vsqlite_vfs::PosixFile;

const PAGE_SIZE: u32 = 4096;
const PAGE_SIZE_USIZE: usize = PAGE_SIZE as usize;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-sqlite3-interop-{prefix}-{pid}-{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn wal_path_for(db_path: &Path) -> PathBuf {
    let mut os: OsString = db_path.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

fn shm_path_for(db_path: &Path) -> PathBuf {
    let mut os: OsString = db_path.as_os_str().to_os_string();
    os.push("-shm");
    PathBuf::from(os)
}

fn run_sqlite3(db_path: &Path, sql: &str) -> String {
    let mut child = Command::new("sqlite3")
        .arg(db_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn local sqlite3 binary");

    child
        .stdin
        .as_mut()
        .expect("open sqlite3 stdin")
        .write_all(sql.as_bytes())
        .expect("write sql to sqlite3 stdin");

    let output = child.wait_with_output().expect("wait for sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed on {}: stdout={} stderr={}",
        db_path.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    String::from_utf8(output.stdout).expect("sqlite3 stdout should be utf-8")
}

/// Runs `sql` in C `sqlite3` with `PRAGMA wal_autocheckpoint = 0;` and captures
/// `.db` + `.db-wal` via `.shell cp` while the connection is still open so that
/// SQLite's last-connection-close checkpoint does not flush/delete `.db-wal`.
/// After `sqlite3` exits, the captured uncheckpointed `.db` and `.db-wal` are
/// moved back into place with no leftover `.db-shm`.
fn run_sqlite3_capture_uncheckpointed(db_path: &Path, sql: &str) -> String {
    let wal_path = wal_path_for(db_path);
    let shm_path = shm_path_for(db_path);
    let _ = fs::remove_file(&shm_path);

    let snap_id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let parent = db_path.parent().expect("db_path must have parent dir");
    let snap_db = parent.join(format!("snap-{snap_id}.db"));
    let snap_wal = parent.join(format!("snap-{snap_id}.db-wal"));

    let wrapped_sql = format!(
        "PRAGMA wal_autocheckpoint = 0;\n\
         {sql}\n\
         .shell cp '{}' '{}'\n\
         .shell cp '{}' '{}'\n",
        db_path.display(),
        snap_db.display(),
        wal_path.display(),
        snap_wal.display(),
    );
    let stdout = run_sqlite3(db_path, &wrapped_sql);

    let _ = fs::remove_file(&shm_path);
    fs::rename(&snap_db, db_path).expect("restore captured .db");
    fs::rename(&snap_wal, &wal_path).expect("restore captured .db-wal");
    stdout
}

/// Verifies every page `1..=total_pages` read through `Pager::open_and_recover`
/// matches `expected_db_bytes` byte-for-byte.
fn assert_pager_matches_db_bytes(db_path: &Path, wal_path: &Path, expected_db_bytes: &[u8]) {
    assert_eq!(
        expected_db_bytes.len() % PAGE_SIZE_USIZE,
        0,
        "database size must be a multiple of page size"
    );
    let total_pages = (expected_db_bytes.len() / PAGE_SIZE_USIZE) as u32;
    assert!(total_pages > 0, "database must have at least one page");

    let db_file = PosixFile::open(db_path).expect("open db file");
    let wal_file = PosixFile::open(wal_path).expect("open wal file");
    let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
        .expect("Pager::open_and_recover");

    pager.begin_read().expect("begin_read");
    for p in 1..=total_pages {
        let pno = PageNo::new(p).expect("nonzero page number");
        let slot = pager.read_page(pno).expect("read_page");
        let got = pager.page_bytes(slot).expect("page_bytes");
        let start = (p as usize - 1) * PAGE_SIZE_USIZE;
        let expected = &expected_db_bytes[start..start + PAGE_SIZE_USIZE];
        assert_eq!(
            got, expected,
            "page {p} mismatch between vsqlite Pager and database file"
        );
        pager.unpin(slot).expect("unpin");
    }
    pager.rollback().expect("end read");
}

fn format_expected_kv(rows: &BTreeMap<i64, String>) -> String {
    let mut out = String::from("ok\n");
    for (id, val) in rows {
        out.push_str(&format!("{id}|{val}\n"));
    }
    out
}

type PageBatch = Vec<(PageNo, Vec<u8>)>;

/// Generates a clean WAL-mode base database plus two multi-page committed
/// transactions (page images) captured from a reference C `sqlite3` database.
fn generate_reference_base_and_tx_pages() -> (Vec<u8>, PageBatch, PageBatch, String) {
    let dir = TempDir::new("ref-pages");
    let base_db = dir.path.join("base.db");
    let ref_db = dir.path.join("ref.db");
    let ref_wal = wal_path_for(&ref_db);
    let captured_wal = dir.path.join("captured.wal");

    let untouched_big = "untouched-".to_string() + &"u".repeat(9000);
    let init_sql = format!(
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE untouched(id INTEGER PRIMARY KEY, payload TEXT);\n\
         INSERT INTO untouched VALUES (1, '{untouched_big}');\n\
         CREATE TABLE items(id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO items VALUES (1, 'base-1');\n\
         INSERT INTO items VALUES (2, 'base-2');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n"
    );
    run_sqlite3(&base_db, &init_sql);

    let base_bytes = fs::read(&base_db).expect("read clean base db");
    fs::copy(&base_db, &ref_db).expect("copy base db");

    let tx1_big = "tx1-".to_string() + &"a".repeat(5500);
    let tx2_big = "tx2-".to_string() + &"b".repeat(5500);
    let tx_sql = format!(
        "PRAGMA wal_autocheckpoint = 0;\n\
         BEGIN;\n\
         INSERT INTO items VALUES (3, '{tx1_big}');\n\
         UPDATE items SET val = 'base-1-tx1' WHERE id = 1;\n\
         COMMIT;\n\
         BEGIN;\n\
         DELETE FROM items WHERE id = 2;\n\
         UPDATE items SET val = 'base-1-tx2' WHERE id = 1;\n\
         INSERT INTO items VALUES (4, '{tx2_big}');\n\
         COMMIT;\n\
         .shell cp '{}' '{}'\n",
        ref_wal.display(),
        captured_wal.display(),
    );
    run_sqlite3(&ref_db, &tx_sql);

    let wal_bytes = fs::read(&captured_wal).expect("read captured reference WAL");
    let (_header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode reference WAL")
        .expect("reference WAL must have valid header");

    let mut commit_boundaries = Vec::new();
    for (i, frame) in frames.iter().enumerate() {
        if frame.header.db_size_after_commit > 0 {
            commit_boundaries.push(i + 1);
        }
    }
    assert_eq!(
        commit_boundaries.len(),
        2,
        "expected exactly 2 commit boundaries in reference WAL"
    );

    let tx1_end = commit_boundaries[0];
    let tx2_end = commit_boundaries[1];

    let mut tx1_map: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
    for frame in &frames[..tx1_end] {
        let pno = PageNo::new(frame.header.page_number).expect("valid page number");
        tx1_map.insert(pno, frame.page_data.clone());
    }
    let mut tx2_map: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
    for frame in &frames[tx1_end..tx2_end] {
        let pno = PageNo::new(frame.header.page_number).expect("valid page number");
        tx2_map.insert(pno, frame.page_data.clone());
    }

    let expected_query_output = format!(
        "ok\n\
         1|base-1-tx2\n\
         3|{tx1_big}\n\
         4|{tx2_big}\n"
    );

    (
        base_bytes,
        tx1_map.into_iter().collect(),
        tx2_map.into_iter().collect(),
        expected_query_output,
    )
}

// ============================================================================
// 1. C sqlite3 writes -> vsqlite checkpoints FULL -> C sqlite3 verifies
// ============================================================================

#[test]
fn sqlite3_writes_vsqlite_checkpoints_full_sqlite3_verifies() {
    let dir = TempDir::new("c-writes-vsqlite-cp-full");
    let db_path = dir.path.join("test.db");
    let wal_path = wal_path_for(&db_path);
    let shm_path = shm_path_for(&db_path);

    let untouched_big = "untouched-".to_string() + &"u".repeat(9000);
    let init_sql = format!(
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE untouched(id INTEGER PRIMARY KEY, payload TEXT);\n\
         INSERT INTO untouched VALUES (1, '{untouched_big}');\n\
         CREATE TABLE items(id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO items VALUES (1, 'init-1');\n\
         INSERT INTO items VALUES (2, 'init-2');\n\
         INSERT INTO items VALUES (3, 'init-3');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n"
    );
    run_sqlite3(&db_path, &init_sql);

    // Multi-page transactions (inserts, updates, deletes) left uncheckpointed in `.db-wal`.
    let big_tx1 = "tx1-".to_string() + &"a".repeat(6000);
    let big_tx2 = "tx2-".to_string() + &"b".repeat(6000);
    let big_tx3 = "tx3-".to_string() + &"c".repeat(6000);
    let write_sql = format!(
        "BEGIN;\n\
         INSERT INTO items VALUES (4, '{big_tx1}');\n\
         INSERT INTO items VALUES (5, 'tx1-small');\n\
         COMMIT;\n\
         BEGIN;\n\
         UPDATE items SET val = 'updated-in-tx2' WHERE id = 1;\n\
         INSERT INTO items VALUES (6, '{big_tx2}');\n\
         COMMIT;\n\
         BEGIN;\n\
         DELETE FROM items WHERE id = 2;\n\
         UPDATE items SET val = 'updated-in-tx3' WHERE id = 3;\n\
         INSERT INTO items VALUES (7, '{big_tx3}');\n\
         COMMIT;\n"
    );
    run_sqlite3_capture_uncheckpointed(&db_path, &write_sql);

    // Inspect pre-checkpoint WAL header and committed frame count.
    let pre_wal = PosixFile::open(&wal_path).expect("open wal before checkpoint");
    let pre_rec = recover_wal_file(&pre_wal).expect("recover pre-checkpoint wal");
    let old_header = pre_rec.header.expect("valid pre-checkpoint wal header");
    assert!(pre_rec.mx_frame > 0, "expected uncheckpointed WAL frames");
    drop(pre_wal);

    // Checkpoint via vsqlite Pager::open_and_recover + Pager::checkpoint(Full).
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
            .expect("Pager::open_and_recover");
        assert_eq!(pager.wal_index().mx_frame(), pre_rec.mx_frame);

        let report = pager
            .checkpoint(CheckpointMode::Full)
            .expect("Pager::checkpoint(Full)");
        assert!(report.log_frames > 0);
        assert_eq!(report.log_frames, pre_rec.mx_frame);
        assert_eq!(report.checkpointed_frames, report.log_frames);
        assert!(report.pages_written > 0);
        assert_eq!(report.new_salt_1, old_header.salt_1.wrapping_add(1));
        assert_eq!(
            report.new_checkpoint_seq,
            old_header.checkpoint_seq.wrapping_add(1)
        );
        assert_eq!(pager.wal_index().mx_frame(), 0);
        assert!(pager.wal_index().is_empty());
    }

    // Verify recover_wal_file now yields mx_frame == 0 with incremented salt_1 & checkpoint_seq.
    let post_wal = PosixFile::open(&wal_path).expect("open wal after checkpoint");
    let post_rec = recover_wal_file(&post_wal).expect("recover post-checkpoint wal");
    let post_header = post_rec.header.expect("valid post-checkpoint wal header");
    assert_eq!(post_rec.mx_frame, 0);
    assert!(post_rec.index.is_empty());
    assert_eq!(post_header.salt_1, old_header.salt_1.wrapping_add(1));
    assert_eq!(post_header.salt_2, old_header.salt_2);
    assert_eq!(
        post_header.checkpoint_seq,
        old_header.checkpoint_seq.wrapping_add(1)
    );
    drop(post_wal);

    // C sqlite3 opens the checkpointed DB (with the reset `.db-wal` still present, no `.db-shm`)
    // and verifies integrity_check == "ok" and all rows.
    let _ = fs::remove_file(&shm_path);
    let output = run_sqlite3(
        &db_path,
        "PRAGMA integrity_check;\n\
         SELECT id, val FROM items ORDER BY id;\n\
         SELECT id, length(payload) FROM untouched ORDER BY id;\n",
    );
    let expected = format!(
        "ok\n\
         1|updated-in-tx2\n\
         3|updated-in-tx3\n\
         4|{big_tx1}\n\
         5|tx1-small\n\
         6|{big_tx2}\n\
         7|{big_tx3}\n\
         1|{}\n",
        untouched_big.len()
    );
    assert_eq!(output, expected);
}

// ============================================================================
// 2. C sqlite3 writes after vsqlite checkpoint (Passive & Full) roundtrip
// ============================================================================

fn run_sqlite3_writes_after_vsqlite_checkpoint(first_mode: CheckpointMode, label: &str) {
    let dir = TempDir::new(&format!("after-cp-{label}"));
    let db_path = dir.path.join("test.db");
    let wal_path = wal_path_for(&db_path);
    let shm_path = shm_path_for(&db_path);

    let init_sql = "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE items(id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO items VALUES (1, 'seed-1');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n";
    run_sqlite3(&db_path, init_sql);

    // Phase 1: C sqlite3 writes TX1 & TX2, leaving frames in `.db-wal`.
    let big_pre = "pre-".to_string() + &"p".repeat(5000);
    let phase1_sql = format!(
        "BEGIN;\n\
         INSERT INTO items VALUES (2, '{big_pre}');\n\
         INSERT INTO items VALUES (3, 'pre-small');\n\
         COMMIT;\n\
         BEGIN;\n\
         UPDATE items SET val = 'seed-1-v2' WHERE id = 1;\n\
         COMMIT;\n"
    );
    run_sqlite3_capture_uncheckpointed(&db_path, &phase1_sql);

    // Phase 2: vsqlite checkpoints using `first_mode` (Passive or Full).
    let (salt_after_first, seq_after_first) = {
        let pre_wal = PosixFile::open(&wal_path).expect("open wal");
        let pre_rec = recover_wal_file(&pre_wal).expect("recover wal");
        let old_hdr = pre_rec.header.expect("valid wal header");
        assert!(pre_rec.mx_frame > 0);
        drop(pre_wal);

        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
            .expect("open_and_recover");
        let report = pager.checkpoint(first_mode).expect("first checkpoint");
        assert!(report.log_frames > 0);
        assert_eq!(report.new_salt_1, old_hdr.salt_1.wrapping_add(1));
        assert_eq!(report.new_checkpoint_seq, old_hdr.checkpoint_seq.wrapping_add(1));
        (report.new_salt_1, report.new_checkpoint_seq)
    };

    // Confirm WAL now recovers with 0 committed frames and updated salt.
    {
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let rec = recover_wal_file(&wal_file).expect("recover wal after first checkpoint");
        let hdr = rec.header.expect("valid header");
        assert_eq!(rec.mx_frame, 0);
        assert_eq!(hdr.salt_1, salt_after_first);
        assert_eq!(hdr.checkpoint_seq, seq_after_first);
    }

    // Phase 3: With vsqlite's reset `.db-wal` still in place (no `.db-shm`),
    // C sqlite3 opens the same DB, checks integrity, and writes new transactions
    // reusing the WAL.
    let big_post = "post-".to_string() + &"q".repeat(5500);
    let phase3_sql = format!(
        "PRAGMA integrity_check;\n\
         BEGIN;\n\
         INSERT INTO items VALUES (4, '{big_post}');\n\
         UPDATE items SET val = 'pre-small-updated' WHERE id = 3;\n\
         COMMIT;\n\
         BEGIN;\n\
         INSERT INTO items VALUES (5, 'post-final');\n\
         COMMIT;\n"
    );
    let phase3_out = run_sqlite3_capture_uncheckpointed(&db_path, &phase3_sql);
    assert_eq!(
        phase3_out.lines().last(),
        Some("ok"),
        "{label}: integrity_check failed when sqlite3 reopened after vsqlite checkpoint (stdout={phase3_out:?})"
    );

    // Phase 4: vsqlite recovers the new WAL frames, reads every page through WAL-first
    // Pager, and checkpoints again.
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
            .expect("open_and_recover after sqlite3 reuse");
        assert!(
            pager.wal_index().mx_frame() > 0,
            "{label}: expected new WAL frames written by sqlite3"
        );

        let rec = recover_wal_file(pager.wal_file().expect("wal attached"))
            .expect("recover second batch");
        assert!(rec.db_size > 0);
        pager.begin_read().expect("begin_read");
        for p in 1..=rec.db_size {
            let pno = PageNo::new(p).expect("nonzero page");
            let slot = pager.read_page(pno).expect("read_page");
            assert_eq!(pager.page_bytes(slot).expect("page_bytes").len(), PAGE_SIZE_USIZE);
            pager.unpin(slot).expect("unpin");
        }
        pager.rollback().expect("end read");

        let report2 = pager
            .checkpoint(CheckpointMode::Full)
            .expect("second checkpoint");
        assert!(report2.log_frames > 0);
        assert_eq!(report2.checkpointed_frames, report2.log_frames);
    }

    // Phase 5: C sqlite3 verifies integrity_check == "ok" and all rows from before
    // and after both checkpoints are intact.
    let _ = fs::remove_file(&shm_path);
    let final_out = run_sqlite3(
        &db_path,
        "PRAGMA integrity_check;\n\
         SELECT id, val FROM items ORDER BY id;\n",
    );
    let expected = format!(
        "ok\n\
         1|seed-1-v2\n\
         2|{big_pre}\n\
         3|pre-small-updated\n\
         4|{big_post}\n\
         5|post-final\n"
    );
    assert_eq!(final_out, expected, "{label}: final row mismatch");
}

#[test]
fn sqlite3_writes_after_vsqlite_checkpoint_roundtrip() {
    run_sqlite3_writes_after_vsqlite_checkpoint(CheckpointMode::Passive, "passive");
    run_sqlite3_writes_after_vsqlite_checkpoint(CheckpointMode::Full, "full");
}

// ============================================================================
// 3. vsqlite WAL commit + checkpoint_full -> C sqlite3 verifies
// ============================================================================

#[test]
fn vsqlite_wal_commit_and_checkpoint_sqlite3_verifies() {
    let (base_bytes, tx1, tx2, expected_output) = generate_reference_base_and_tx_pages();
    let dir = TempDir::new("vsqlite-commit-cp");
    let db_path = dir.path.join("test.db");
    let wal_path = wal_path_for(&db_path);
    let shm_path = shm_path_for(&db_path);

    fs::write(&db_path, &base_bytes).expect("write base db");

    let initial_seq = 5u32;
    let initial_salt1 = 0x1234_5678u32;
    let initial_salt2 = 0x9abc_def0u32;

    // Commit TX1 and TX2 via vsqlite Pager + WalWriter.
    let total_frames = (tx1.len() + tx2.len()) as u64;
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open_with(&wal_path, true).expect("create wal");
        let capacity = tx1.len().max(tx2.len()) + 4;
        let mut pager = Pager::new(db_file, PAGE_SIZE_USIZE, capacity).expect("new pager");
        let mut wal = WalWriter::create(
            wal_file,
            PAGE_SIZE,
            initial_seq,
            initial_salt1,
            initial_salt2,
            WalChecksumEndian::LittleEndian,
        )
        .expect("create WalWriter");

        pager.begin_write().expect("begin TX1");
        for (pno, bytes) in &tx1 {
            let slot = pager.write_page(*pno, bytes).expect("write TX1 page");
            pager.unpin(slot).expect("unpin TX1 page");
        }
        pager.commit(&mut wal).expect("commit TX1");

        pager.begin_write().expect("begin TX2");
        for (pno, bytes) in &tx2 {
            let slot = pager.write_page(*pno, bytes).expect("write TX2 page");
            pager.unpin(slot).expect("unpin TX2 page");
        }
        pager.commit(&mut wal).expect("commit TX2");
        assert_eq!(wal.frame_count(), total_frames);
    }

    // Run checkpoint_full directly on PosixFile handles.
    {
        let mut db_file = PosixFile::open(&db_path).expect("open db for checkpoint");
        let mut wal_file = PosixFile::open(&wal_path).expect("open wal for checkpoint");
        let report = checkpoint_full(&mut db_file, &mut wal_file).expect("checkpoint_full");
        assert_eq!(report.log_frames, total_frames);
        assert_eq!(report.checkpointed_frames, total_frames);
        assert!(report.pages_written > 0);
        assert_eq!(report.new_salt_1, initial_salt1.wrapping_add(1));
        assert_eq!(report.new_checkpoint_seq, initial_seq.wrapping_add(1));

        let rec = recover_wal_file(&wal_file).expect("recover post-checkpoint wal");
        assert_eq!(rec.mx_frame, 0);
        let hdr = rec.header.expect("valid header");
        assert_eq!(hdr.salt_1, initial_salt1.wrapping_add(1));
        assert_eq!(hdr.salt_2, initial_salt2);
        assert_eq!(hdr.checkpoint_seq, initial_seq.wrapping_add(1));
    }

    // C sqlite3 opens the resulting `.db` + `.db-wal` and verifies integrity & rows.
    let _ = fs::remove_file(&shm_path);
    let output = run_sqlite3(
        &db_path,
        "PRAGMA integrity_check;\n\
         SELECT id, val FROM items ORDER BY id;\n",
    );
    assert_eq!(output, expected_output);
}

// ============================================================================
// 4. C sqlite3 checkpoint (FULL & TRUNCATE) -> vsqlite recovers and reads
// ============================================================================

#[test]
fn sqlite3_checkpoint_vsqlite_recovers_and_reads() {
    // --- Case A: PRAGMA wal_checkpoint(FULL) ---
    {
        let dir = TempDir::new("c-cp-full");
        let db_path = dir.path.join("full.db");
        let wal_path = wal_path_for(&db_path);
        let captured_db = dir.path.join("captured_full.db");
        let captured_wal = dir.path.join("captured_full.db-wal");

        let big1 = "full-1-".to_string() + &"f".repeat(6000);
        let big2 = "full-2-".to_string() + &"g".repeat(6000);
        let sql = format!(
            "PRAGMA page_size = 4096;\n\
             PRAGMA journal_mode = WAL;\n\
             PRAGMA wal_autocheckpoint = 0;\n\
             CREATE TABLE t(id INTEGER PRIMARY KEY, val TEXT);\n\
             BEGIN;\n\
             INSERT INTO t VALUES (1, '{big1}');\n\
             INSERT INTO t VALUES (2, 'small');\n\
             COMMIT;\n\
             BEGIN;\n\
             UPDATE t SET val = 'small-updated' WHERE id = 2;\n\
             INSERT INTO t VALUES (3, '{big2}');\n\
             COMMIT;\n\
             PRAGMA wal_checkpoint(FULL);\n\
             .shell cp '{}' '{}'\n\
             .shell cp '{}' '{}'\n",
            db_path.display(),
            captured_db.display(),
            wal_path.display(),
            captured_wal.display(),
        );
        let out = run_sqlite3(&db_path, &sql);
        let cp_line = out
            .lines()
            .last()
            .expect("expected PRAGMA wal_checkpoint(FULL) output");
        assert!(
            cp_line.starts_with("0|"),
            "expected busy=0 from PRAGMA wal_checkpoint(FULL), got: {cp_line}"
        );

        // 1. Recover and read captured `.db` + `.db-wal` (while WAL file still exists).
        let captured_db_bytes = fs::read(&captured_db).expect("read captured full db");
        assert_pager_matches_db_bytes(&captured_db, &captured_wal, &captured_db_bytes);

        // 2. Also verify cleanly-closed `.db` paired with an empty `.db-wal`.
        let closed_db_bytes = fs::read(&db_path).expect("read closed full db");
        let empty_wal = dir.path.join("empty.db-wal");
        fs::write(&empty_wal, []).expect("create empty wal");
        {
            let db_file = PosixFile::open(&db_path).expect("open closed db");
            let wal_file = PosixFile::open(&empty_wal).expect("open empty wal");
            let pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
                .expect("open_and_recover with empty wal");
            assert_eq!(pager.wal_index().mx_frame(), 0);
        }
        assert_pager_matches_db_bytes(&db_path, &empty_wal, &closed_db_bytes);
    }

    // --- Case B: PRAGMA wal_checkpoint(TRUNCATE) ---
    {
        let dir = TempDir::new("c-cp-truncate");
        let db_path = dir.path.join("trunc.db");
        let wal_path = wal_path_for(&db_path);
        let captured_db = dir.path.join("captured_trunc.db");
        let captured_wal = dir.path.join("captured_trunc.db-wal");

        let big1 = "trunc-1-".to_string() + &"t".repeat(6500);
        let big2 = "trunc-2-".to_string() + &"r".repeat(6500);
        let sql = format!(
            "PRAGMA page_size = 4096;\n\
             PRAGMA journal_mode = WAL;\n\
             PRAGMA wal_autocheckpoint = 0;\n\
             CREATE TABLE t(id INTEGER PRIMARY KEY, val TEXT);\n\
             BEGIN;\n\
             INSERT INTO t VALUES (1, '{big1}');\n\
             INSERT INTO t VALUES (2, '{big2}');\n\
             COMMIT;\n\
             BEGIN;\n\
             DELETE FROM t WHERE id = 1;\n\
             INSERT INTO t VALUES (3, 'after-delete');\n\
             COMMIT;\n\
             PRAGMA wal_checkpoint(TRUNCATE);\n\
             .shell cp '{}' '{}'\n\
             .shell cp '{}' '{}'\n",
            db_path.display(),
            captured_db.display(),
            wal_path.display(),
            captured_wal.display(),
        );
        let out = run_sqlite3(&db_path, &sql);
        let cp_line = out
            .lines()
            .last()
            .expect("expected PRAGMA wal_checkpoint(TRUNCATE) output");
        assert_eq!(
            cp_line, "0|0|0",
            "expected 0|0|0 from PRAGMA wal_checkpoint(TRUNCATE), got: {cp_line}"
        );

        let wal_len = fs::metadata(&captured_wal)
            .expect("stat captured truncated wal")
            .len();
        assert_eq!(wal_len, 0, "TRUNCATE checkpoint must leave 0-byte WAL");

        let db_file = PosixFile::open(&captured_db).expect("open captured trunc db");
        let wal_file = PosixFile::open(&captured_wal).expect("open captured trunc wal");
        let pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
            .expect("open_and_recover after TRUNCATE");
        assert_eq!(pager.wal_index().mx_frame(), 0);
        assert!(pager.wal_index().is_empty());
        drop(pager);

        let captured_db_bytes = fs::read(&captured_db).expect("read captured trunc db");
        assert_pager_matches_db_bytes(&captured_db, &captured_wal, &captured_db_bytes);
    }
}

// ============================================================================
// 5. Multi-cycle alternating C sqlite3 and vsqlite checkpoints
// ============================================================================

#[test]
fn multi_cycle_alternating_sqlite3_and_vsqlite_checkpoints() {
    let dir = TempDir::new("multi-cycle");
    let db_path = dir.path.join("alternating.db");
    let wal_path = wal_path_for(&db_path);
    let shm_path = shm_path_for(&db_path);

    let mut expected_rows: BTreeMap<i64, String> = BTreeMap::new();
    expected_rows.insert(1, "seed-row".to_string());

    let untouched_big = "anchor-".to_string() + &"x".repeat(8500);
    let init_sql = format!(
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE untouched(id INTEGER PRIMARY KEY, payload TEXT);\n\
         INSERT INTO untouched VALUES (1, '{untouched_big}');\n\
         CREATE TABLE kv(id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO kv VALUES (1, 'seed-row');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n"
    );
    run_sqlite3(&db_path, &init_sql);

    for cycle in 1..=4i64 {
        // --- Half 1: C sqlite3 writes -> vsqlite checkpoints -> C sqlite3 verifies ---
        let id_a = cycle * 10 + 1;
        let id_b = cycle * 10 + 2;
        let big_val_a = format!("c{cycle}-a-") + &"a".repeat(5000);
        let updated_seed = format!("seed-after-vsqlite-cycle-{cycle}");

        let mut sql_a = format!(
            "BEGIN;\n\
             INSERT INTO kv VALUES ({id_a}, '{big_val_a}');\n\
             INSERT INTO kv VALUES ({id_b}, 'c{cycle}-b-small');\n\
             COMMIT;\n\
             BEGIN;\n\
             UPDATE kv SET val = '{updated_seed}' WHERE id = 1;\n"
        );
        if cycle > 1 {
            let prev_small = (cycle - 1) * 10 + 2;
            sql_a.push_str(&format!("DELETE FROM kv WHERE id = {prev_small};\n"));
            expected_rows.remove(&prev_small);
        }
        sql_a.push_str("COMMIT;\n");

        expected_rows.insert(id_a, big_val_a);
        expected_rows.insert(id_b, format!("c{cycle}-b-small"));
        expected_rows.insert(1, updated_seed);

        run_sqlite3_capture_uncheckpointed(&db_path, &sql_a);

        // vsqlite recovers & checkpoints (alternating Full / Passive across cycles).
        let mode = if cycle % 2 == 1 {
            CheckpointMode::Full
        } else {
            CheckpointMode::Passive
        };
        {
            let pre_wal = PosixFile::open(&wal_path).expect("open wal");
            let pre_rec = recover_wal_file(&pre_wal).expect("recover wal");
            let old_hdr = pre_rec.header.expect("valid header");
            assert!(pre_rec.mx_frame > 0, "cycle {cycle}: expected WAL frames");
            drop(pre_wal);

            let db_file = PosixFile::open(&db_path).expect("open db");
            let wal_file = PosixFile::open(&wal_path).expect("open wal");
            let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 16)
                .expect("open_and_recover");
            let report = pager.checkpoint(mode).expect("vsqlite checkpoint");
            assert_eq!(report.log_frames, pre_rec.mx_frame);
            assert_eq!(report.checkpointed_frames, report.log_frames);
            assert_eq!(report.new_salt_1, old_hdr.salt_1.wrapping_add(1));
            assert_eq!(
                report.new_checkpoint_seq,
                old_hdr.checkpoint_seq.wrapping_add(1)
            );
        }

        // Verify post-checkpoint WAL is logically empty.
        {
            let wal_file = PosixFile::open(&wal_path).expect("open wal");
            let post_rec = recover_wal_file(&wal_file).expect("recover post-cp wal");
            assert_eq!(post_rec.mx_frame, 0);
        }

        // C sqlite3 verifies integrity & exact rows after vsqlite checkpoint.
        let _ = fs::remove_file(&shm_path);
        let verify_a = run_sqlite3(
            &db_path,
            "PRAGMA integrity_check;\n\
             SELECT id, val FROM kv ORDER BY id;\n",
        );
        assert_eq!(
            verify_a,
            format_expected_kv(&expected_rows),
            "cycle {cycle}: sqlite3 verification failed after vsqlite checkpoint"
        );

        // --- Half 2: C sqlite3 writes & PRAGMA wal_checkpoint(FULL) -> vsqlite recovers & reads ---
        let id_c = cycle * 10 + 3;
        let big_val_c = format!("c{cycle}-c-") + &"c".repeat(5200);
        let updated_seed_2 = format!("seed-after-sqlite3-cp-cycle-{cycle}");
        expected_rows.insert(id_c, big_val_c.clone());
        expected_rows.insert(1, updated_seed_2.clone());

        let snap_db = dir.path.join(format!("cycle-{cycle}-c-cp.db"));
        let snap_wal = dir.path.join(format!("cycle-{cycle}-c-cp.db-wal"));
        let sql_b = format!(
            "PRAGMA wal_autocheckpoint = 0;\n\
             BEGIN;\n\
             INSERT INTO kv VALUES ({id_c}, '{big_val_c}');\n\
             UPDATE kv SET val = '{updated_seed_2}' WHERE id = 1;\n\
             COMMIT;\n\
             PRAGMA wal_checkpoint(FULL);\n\
             .shell cp '{}' '{}'\n\
             .shell cp '{}' '{}'\n",
            db_path.display(),
            snap_db.display(),
            wal_path.display(),
            snap_wal.display(),
        );
        let out_b = run_sqlite3(&db_path, &sql_b);
        let cp_line = out_b
            .lines()
            .last()
            .expect("expected PRAGMA wal_checkpoint(FULL) output");
        assert!(
            cp_line.starts_with("0|"),
            "cycle {cycle}: expected busy=0 from PRAGMA wal_checkpoint(FULL), got: {cp_line}"
        );

        // vsqlite recovers & verifies every page matches the checkpointed `.db` byte-for-byte.
        let snap_db_bytes = fs::read(&snap_db).expect("read sqlite3-checkpointed db");
        assert_pager_matches_db_bytes(&snap_db, &snap_wal, &snap_db_bytes);

        // Final integrity check for the cycle.
        let verify_b = run_sqlite3(
            &db_path,
            "PRAGMA integrity_check;\n\
             SELECT id, val FROM kv ORDER BY id;\n",
        );
        assert_eq!(
            verify_b,
            format_expected_kv(&expected_rows),
            "cycle {cycle}: sqlite3 verification failed after sqlite3 checkpoint"
        );
    }
}
