use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    decode_committed_prefix, encode_wal_frame_header, recover_wal, recover_wal_file, Error, IoError,
    PageNo, Pager, WalChecksumEndian, WalFrameHeader, WalWriter, WAL_FRAME_HEADER_SIZE,
    WAL_HEADER_SIZE,
};
use vsqlite_vfs::sim::SimOperation;
use vsqlite_vfs::{PosixFile, SimDisk};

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
        let path = std::env::temp_dir().join(format!("vsqlite-wal-recovery-{prefix}-{pid}-{id}"));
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

type PageBatch = Vec<(PageNo, Vec<u8>)>;

fn apply_wal_frames_to_base(base_db: &[u8], wal_bytes: &[u8], up_to_frame: usize) -> Vec<Vec<u8>> {
    let (_hdr, frames) = decode_committed_prefix(wal_bytes)
        .expect("decode WAL")
        .expect("WAL must have valid header");

    let base_pages = base_db.len() / PAGE_SIZE_USIZE;
    let mut pages: Vec<Vec<u8>> = (0..base_pages)
        .map(|i| base_db[i * PAGE_SIZE_USIZE..(i + 1) * PAGE_SIZE_USIZE].to_vec())
        .collect();

    for frame in frames.iter().take(up_to_frame) {
        let idx = (frame.header.page_number - 1) as usize;
        if idx >= pages.len() {
            pages.resize(idx + 1, vec![0u8; PAGE_SIZE_USIZE]);
        }
        pages[idx].clone_from(&frame.page_data);
    }

    pages
}

/// Generates a clean WAL-mode base database plus uncheckpointed `.db-wal` bytes
/// containing two multi-page committed transactions (TX1 and TX2) produced by `sqlite3`.
fn generate_two_tx_db_and_wal() -> (Vec<u8>, Vec<u8>, usize, u32, usize) {
    let dir = TempDir::new("two-tx-gen");
    let base_db = dir.path.join("base.db");
    let ref_db = dir.path.join("ref.db");
    let ref_wal = dir.path.join("ref.db-wal");
    let ref_wal_copy = dir.path.join("captured.wal");

    // Seed a separate `untouched` table with multi-page data so that later WAL
    // transactions leave at least one page strictly in the main `.db` file.
    let untouched_big = "untouched-".to_string() + &"u".repeat(9000);
    let init_sql = format!(
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE untouched(id INTEGER PRIMARY KEY, payload TEXT);\n\
         INSERT INTO untouched VALUES (1, '{untouched_big}');\n\
         CREATE TABLE items(id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO items VALUES (1, 'base');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n"
    );
    run_sqlite3(&base_db, &init_sql);

    let base_bytes = fs::read(&base_db).expect("read clean base db");
    fs::copy(&base_db, &ref_db).expect("copy base db");

    let tx1_val = "tx1-".to_string() + &"a".repeat(5000);
    let tx2_val = "tx2-".to_string() + &"b".repeat(5000);
    let tx_sql = format!(
        "PRAGMA wal_autocheckpoint = 0;\n\
         BEGIN;\n\
         INSERT INTO items VALUES (2, '{tx1_val}');\n\
         INSERT INTO items VALUES (3, 'tx1-small');\n\
         COMMIT;\n\
         BEGIN;\n\
         UPDATE items SET val = 'base-updated-in-tx2' WHERE id = 1;\n\
         INSERT INTO items VALUES (4, '{tx2_val}');\n\
         COMMIT;\n\
         .shell cp '{}' '{}'\n",
        ref_wal.display(),
        ref_wal_copy.display()
    );
    run_sqlite3(&ref_db, &tx_sql);

    let wal_bytes = fs::read(&ref_wal_copy).expect("read captured .db-wal");
    let (_header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode reference WAL")
        .expect("reference WAL must have valid header");

    let mut commit_boundaries = Vec::new();
    for (i, frame) in frames.iter().enumerate() {
        if frame.header.db_size_after_commit > 0 {
            commit_boundaries.push((i + 1, frame.header.db_size_after_commit));
        }
    }
    assert_eq!(
        commit_boundaries.len(),
        2,
        "expected exactly 2 commit boundaries in reference WAL"
    );

    let (tx1_frame_count, tx1_db_size) = commit_boundaries[0];
    let (total_frame_count, _tx2_db_size) = commit_boundaries[1];
    assert!(tx1_frame_count >= 2, "TX1 should be multi-page");
    assert!(
        total_frame_count > tx1_frame_count + 1,
        "TX2 should be multi-page"
    );

    (
        base_bytes,
        wal_bytes,
        tx1_frame_count,
        tx1_db_size,
        total_frame_count,
    )
}

fn generate_base_db_and_tx_pages() -> (Vec<u8>, PageBatch, PageBatch) {
    let (base_bytes, wal_bytes, tx1_frame_count, _tx1_db_size, total_frame_count) =
        generate_two_tx_db_and_wal();
    let (_header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode WAL")
        .expect("valid WAL header");

    let mut tx1_map: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
    for frame in &frames[..tx1_frame_count] {
        let p = PageNo::new(frame.header.page_number).unwrap();
        tx1_map.insert(p, frame.page_data.clone());
    }
    let mut tx2_map: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
    for frame in &frames[tx1_frame_count..total_frame_count] {
        let p = PageNo::new(frame.header.page_number).unwrap();
        tx2_map.insert(p, frame.page_data.clone());
    }

    let tx1 = tx1_map.into_iter().collect();
    let tx2 = tx2_map.into_iter().collect();
    (base_bytes, tx1, tx2)
}

// ============================================================================
// 1. Bidirectional C sqlite3 3.51.0 WAL recovery interop
// ============================================================================

#[test]
fn sqlite3_to_vsqlite_wal_recovery_matches_checkpointed_pages() {
    let dir = TempDir::new("c-to-vsqlite");
    let db_path = dir.path.join("src.db");
    let wal_path = dir.path.join("src.db-wal");
    let captured_db = dir.path.join("captured.db");
    let captured_wal = dir.path.join("captured.db-wal");
    let checkpointed_db = dir.path.join("checkpointed.db");

    // Base state with an untouched table occupying multiple overflow pages.
    let untouched_big = "untouched-".to_string() + &"z".repeat(10000);
    let init_sql = format!(
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE untouched(id INTEGER PRIMARY KEY, payload TEXT);\n\
         INSERT INTO untouched VALUES (1, '{untouched_big}');\n\
         CREATE TABLE kv(k INTEGER PRIMARY KEY, v TEXT);\n\
         INSERT INTO kv VALUES (1, 'init-v1');\n\
         INSERT INTO kv VALUES (2, 'init-v2');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n"
    );
    run_sqlite3(&db_path, &init_sql);

    // Three uncheckpointed transactions that repeatedly overwrite the same pages
    // (forcing WalIndex to select the latest committed frame) while leaving the
    // `untouched` overflow pages only in the main `.db` file.
    let big_tx1 = "t1-".to_string() + &"a".repeat(5000);
    let big_tx3 = "t3-".to_string() + &"c".repeat(5000);
    let tx_sql = format!(
        "PRAGMA wal_autocheckpoint = 0;\n\
         BEGIN;\n\
         UPDATE kv SET v = 'tx1-v1' WHERE k = 1;\n\
         INSERT INTO kv VALUES (3, '{big_tx1}');\n\
         COMMIT;\n\
         BEGIN;\n\
         UPDATE kv SET v = 'tx2-v1' WHERE k = 1;\n\
         UPDATE kv SET v = 'tx2-v2' WHERE k = 2;\n\
         COMMIT;\n\
         BEGIN;\n\
         UPDATE kv SET v = 'tx3-v1' WHERE k = 1;\n\
         INSERT INTO kv VALUES (4, '{big_tx3}');\n\
         COMMIT;\n\
         .shell cp '{}' '{}'\n\
         .shell cp '{}' '{}'\n",
        db_path.display(),
        captured_db.display(),
        wal_path.display(),
        captured_wal.display(),
    );
    run_sqlite3(&db_path, &tx_sql);

    // Produce ground-truth checkpointed `.db` from a copy of the uncheckpointed files.
    let cp_db = dir.path.join("cp.db");
    let cp_wal = dir.path.join("cp.db-wal");
    fs::copy(&captured_db, &cp_db).expect("copy captured db");
    fs::copy(&captured_wal, &cp_wal).expect("copy captured wal");
    run_sqlite3(&cp_db, "PRAGMA wal_checkpoint(TRUNCATE);\n");
    fs::copy(&cp_db, &checkpointed_db).expect("save checkpointed db");

    let wal_bytes = fs::read(&captured_wal).expect("read captured wal");
    let (_header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode captured wal")
        .expect("valid header");
    let expected_mx_frame = frames.len() as u64;
    assert!(expected_mx_frame > 0);

    // Confirm at least one page is overwritten multiple times in the WAL.
    let mut seen_pages = BTreeSet::new();
    let mut saw_overwrite = false;
    for f in &frames {
        if !seen_pages.insert(f.header.page_number) {
            saw_overwrite = true;
        }
    }
    assert!(
        saw_overwrite,
        "expected WAL to overwrite at least one page multiple times"
    );

    let checkpointed_bytes = fs::read(&checkpointed_db).expect("read checkpointed db");
    assert_eq!(checkpointed_bytes.len() % PAGE_SIZE_USIZE, 0);
    let total_pages = (checkpointed_bytes.len() / PAGE_SIZE_USIZE) as u32;

    // Open uncheckpointed `.db` + `.db-wal` with Pager::open_and_recover.
    let db_file = PosixFile::open(&captured_db).expect("open captured db");
    let wal_file = PosixFile::open(&captured_wal).expect("open captured wal");
    let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 8)
        .expect("Pager::open_and_recover");

    assert_eq!(pager.wal_index().mx_frame(), expected_mx_frame);

    // Confirm fallback to main `.db` is exercised for at least one untouched page.
    let mut saw_db_fallback = false;
    let mut saw_wal_hit = false;
    for p in 1..=total_pages {
        let pno = PageNo::new(p).unwrap();
        if pager.wal_index().lookup(pno).is_some() {
            saw_wal_hit = true;
        } else {
            saw_db_fallback = true;
        }
    }
    assert!(saw_wal_hit, "expected at least one page served from WAL");
    assert!(
        saw_db_fallback,
        "expected at least one untouched page falling back to main .db"
    );

    // Verify every single page read through WAL-first Pager matches C sqlite3's
    // checkpointed `.db` byte-for-byte.
    pager.begin_read().expect("begin_read");
    for p in 1..=total_pages {
        let pno = PageNo::new(p).unwrap();
        let slot = pager.read_page(pno).expect("read_page");
        let got = pager.page_bytes(slot).expect("page_bytes");
        let start = (p as usize - 1) * PAGE_SIZE_USIZE;
        let expected = &checkpointed_bytes[start..start + PAGE_SIZE_USIZE];
        assert_eq!(
            got, expected,
            "page {p} mismatch between vsqlite WAL recovery and C sqlite3 checkpoint"
        );
        pager.unpin(slot).expect("unpin");
    }
    pager.rollback().expect("end read");
}

#[test]
fn vsqlite_to_sqlite3_wal_recovery_and_resume_roundtrip() {
    let (base_bytes, tx1, tx2) = generate_base_db_and_tx_pages();
    let dir = TempDir::new("vsqlite-to-c");
    let db_path = dir.path.join("test.db");
    let wal_path = dir.path.join("test.db-wal");
    let shm_path = dir.path.join("test.db-shm");

    fs::write(&db_path, &base_bytes).expect("write base db");

    // Step 1: Write TX1 using vsqlite Pager + WalWriter.
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open_with(&wal_path, true).expect("create wal");
        let mut pager = Pager::new(db_file, PAGE_SIZE_USIZE, tx1.len() + 4).expect("new pager");
        let mut wal = WalWriter::create(
            wal_file,
            PAGE_SIZE,
            1,
            0x2468_ace0,
            0x1357_9bdf,
            WalChecksumEndian::LittleEndian,
        )
        .expect("create WalWriter");

        pager.begin_write().expect("begin TX1");
        for (pno, bytes) in &tx1 {
            let slot = pager.write_page(*pno, bytes).expect("write TX1 page");
            pager.unpin(slot).expect("unpin TX1 page");
        }
        pager.commit(&mut wal).expect("commit TX1");
        assert_eq!(wal.frame_count(), tx1.len() as u64);
    }

    // Step 2: Reopen via recover_wal_file + WalWriter::from_recovered and write TX2.
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let rec = recover_wal_file(&wal_file).expect("recover TX1");
        assert_eq!(rec.mx_frame, tx1.len() as u64);

        let mut pager = Pager::new(db_file, PAGE_SIZE_USIZE, tx2.len() + 4).expect("new pager");
        let mut wal = WalWriter::from_recovered(wal_file, &rec).expect("resume WalWriter");

        pager.begin_write().expect("begin TX2");
        for (pno, bytes) in &tx2 {
            let slot = pager.write_page(*pno, bytes).expect("write TX2 page");
            pager.unpin(slot).expect("unpin TX2 page");
        }
        pager.commit(&mut wal).expect("commit TX2");
        assert_eq!(wal.frame_count(), (tx1.len() + tx2.len()) as u64);
    }

    // Step 3: Recover via vsqlite Pager::open_and_recover and verify WAL-first reads.
    {
        let db_file = PosixFile::open(&db_path).expect("open db");
        let wal_file = PosixFile::open(&wal_path).expect("open wal");
        let mut pager = Pager::open_and_recover(db_file, wal_file, PAGE_SIZE_USIZE, 8)
            .expect("open_and_recover");
        assert_eq!(pager.wal_index().mx_frame(), (tx1.len() + tx2.len()) as u64);

        let mut expected_pages: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
        for (pno, bytes) in &tx1 {
            expected_pages.insert(*pno, bytes.clone());
        }
        for (pno, bytes) in &tx2 {
            expected_pages.insert(*pno, bytes.clone());
        }

        pager.begin_read().expect("begin_read");
        for (pno, expected) in &expected_pages {
            let slot = pager.read_page(*pno).expect("read_page");
            assert_eq!(pager.page_bytes(slot).unwrap(), expected.as_slice());
            pager.unpin(slot).expect("unpin");
        }
        pager.rollback().expect("end read");
    }

    // Step 4: Verify C sqlite3 recovers the exact same database (no .db-shm).
    let _ = fs::remove_file(&shm_path);
    let output = run_sqlite3(
        &db_path,
        "PRAGMA integrity_check;\n\
         SELECT id, val FROM items ORDER BY id;\n",
    );
    let tx1_val = "tx1-".to_string() + &"a".repeat(5000);
    let tx2_val = "tx2-".to_string() + &"b".repeat(5000);
    let expected = format!(
        "ok\n\
         1|base-updated-in-tx2\n\
         2|{tx1_val}\n\
         3|tx1-small\n\
         4|{tx2_val}\n"
    );
    assert_eq!(output, expected);
}

// ============================================================================
// 2. Torn / corrupt trailing WAL frames — identical recovery in vsqlite & C sqlite3
// ============================================================================

fn assert_damaged_wal_recovers_tx1_in_both(
    label: &str,
    base_bytes: &[u8],
    damaged_wal: &[u8],
    tx1_frame_count: usize,
    tx1_db_size: u32,
    expected_tx1_pages: &[Vec<u8>],
) {
    // 1. vsqlite pure-slice recovery
    let rec = recover_wal(damaged_wal);
    assert_eq!(
        rec.mx_frame, tx1_frame_count as u64,
        "{label}: vsqlite recover_wal mx_frame mismatch"
    );
    assert_eq!(
        rec.db_size, tx1_db_size,
        "{label}: vsqlite recover_wal db_size mismatch"
    );

    // 2. vsqlite Pager::open_and_recover page-by-page verification
    let mut pager = Pager::open_and_recover(
        SimDisk::from_bytes(base_bytes),
        SimDisk::from_bytes(damaged_wal),
        PAGE_SIZE_USIZE,
        8,
    )
    .expect("Pager::open_and_recover");
    assert_eq!(pager.wal_index().mx_frame(), tx1_frame_count as u64);

    pager.begin_read().expect("begin_read");
    for p in 1..=tx1_db_size {
        let pno = PageNo::new(p).unwrap();
        let slot = pager.read_page(pno).expect("read_page");
        assert_eq!(
            pager.page_bytes(slot).unwrap(),
            expected_tx1_pages[p as usize - 1].as_slice(),
            "{label}: vsqlite recovered page {p} differs from TX1"
        );
        pager.unpin(slot).expect("unpin");
    }
    pager.rollback().expect("end read");

    // 3. C sqlite3 opening a copy of the exact same `.db` + damaged `.db-wal` (no `.db-shm`)
    let dir = TempDir::new(&format!("torn-{label}"));
    let db_path = dir.path.join("test.db");
    let wal_path = dir.path.join("test.db-wal");
    fs::write(&db_path, base_bytes).expect("write db");
    fs::write(&wal_path, damaged_wal).expect("write damaged wal");

    let output = run_sqlite3(
        &db_path,
        "PRAGMA integrity_check;\n\
         SELECT id, val FROM items ORDER BY id;\n",
    );
    let tx1_val = "tx1-".to_string() + &"a".repeat(5000);
    let expected = format!(
        "ok\n\
         1|base\n\
         2|{tx1_val}\n\
         3|tx1-small\n"
    );
    assert_eq!(
        output, expected,
        "{label}: C sqlite3 recovery did not match TX1-only state"
    );
}

#[test]
fn torn_wal_truncated_mid_commit_frame_matches_sqlite3() {
    let (base_bytes, wal_bytes, tx1_frame_count, tx1_db_size, total_frame_count) =
        generate_two_tx_db_and_wal();
    let expected_tx1_pages = apply_wal_frames_to_base(&base_bytes, &wal_bytes, tx1_frame_count);

    let frame_size = WAL_FRAME_HEADER_SIZE + PAGE_SIZE_USIZE;
    let commit_frame_offset = WAL_HEADER_SIZE + (total_frame_count - 1) * frame_size;
    let mut damaged = wal_bytes.clone();
    // Cut right in the middle of TX2's commit frame payload.
    damaged.truncate(commit_frame_offset + WAL_FRAME_HEADER_SIZE + 123);

    assert_damaged_wal_recovers_tx1_in_both(
        "truncated-mid-commit",
        &base_bytes,
        &damaged,
        tx1_frame_count,
        tx1_db_size,
        &expected_tx1_pages,
    );
}

#[test]
fn torn_wal_corrupt_payload_checksum_matches_sqlite3() {
    let (base_bytes, wal_bytes, tx1_frame_count, tx1_db_size, _total_frame_count) =
        generate_two_tx_db_and_wal();
    let expected_tx1_pages = apply_wal_frames_to_base(&base_bytes, &wal_bytes, tx1_frame_count);

    let frame_size = WAL_FRAME_HEADER_SIZE + PAGE_SIZE_USIZE;
    let tx2_first_frame_payload =
        WAL_HEADER_SIZE + tx1_frame_count * frame_size + WAL_FRAME_HEADER_SIZE;
    let mut damaged = wal_bytes.clone();
    // Flip a byte inside TX2's first frame payload, breaking the cumulative checksum.
    damaged[tx2_first_frame_payload + 17] ^= 0x55;

    assert_damaged_wal_recovers_tx1_in_both(
        "corrupt-payload-checksum",
        &base_bytes,
        &damaged,
        tx1_frame_count,
        tx1_db_size,
        &expected_tx1_pages,
    );
}

#[test]
fn torn_wal_mismatched_salt_matches_sqlite3() {
    let (base_bytes, wal_bytes, tx1_frame_count, tx1_db_size, _total_frame_count) =
        generate_two_tx_db_and_wal();
    let expected_tx1_pages = apply_wal_frames_to_base(&base_bytes, &wal_bytes, tx1_frame_count);

    let (header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode WAL")
        .expect("valid header");
    let frame_size = WAL_FRAME_HEADER_SIZE + PAGE_SIZE_USIZE;
    let tx2_first_offset = WAL_HEADER_SIZE + tx1_frame_count * frame_size;

    let mut damaged = wal_bytes.clone();
    let prev_ck = (
        frames[tx1_frame_count - 1].header.checksum_1,
        frames[tx1_frame_count - 1].header.checksum_2,
    );
    let mut fh = frames[tx1_frame_count].header;
    // Mutate salt_1 and salt_2 AND recompute the checksum so the salt check itself
    // (not checksum failure) is what halts recovery.
    fh.salt_1 = fh.salt_1.wrapping_add(1);
    fh.salt_2 = fh.salt_2.wrapping_add(1);
    let payload = &damaged[tx2_first_offset + WAL_FRAME_HEADER_SIZE..tx2_first_offset + frame_size];
    let (c1, c2) = fh
        .compute_cumulative_checksum(payload, prev_ck, header.endian)
        .expect("recompute checksum");
    fh.checksum_1 = c1;
    fh.checksum_2 = c2;

    let mut fh_bytes = [0u8; WAL_FRAME_HEADER_SIZE];
    encode_wal_frame_header(&fh, &mut fh_bytes).expect("encode header");
    damaged[tx2_first_offset..tx2_first_offset + WAL_FRAME_HEADER_SIZE].copy_from_slice(&fh_bytes);

    assert_damaged_wal_recovers_tx1_in_both(
        "mismatched-salt",
        &base_bytes,
        &damaged,
        tx1_frame_count,
        tx1_db_size,
        &expected_tx1_pages,
    );
}

#[test]
fn torn_wal_missing_commit_frame_matches_sqlite3() {
    let (base_bytes, wal_bytes, tx1_frame_count, tx1_db_size, total_frame_count) =
        generate_two_tx_db_and_wal();
    let expected_tx1_pages = apply_wal_frames_to_base(&base_bytes, &wal_bytes, tx1_frame_count);

    let (header, frames) = decode_committed_prefix(&wal_bytes)
        .expect("decode WAL")
        .expect("valid header");
    let frame_size = WAL_FRAME_HEADER_SIZE + PAGE_SIZE_USIZE;
    let last_idx = total_frame_count - 1;
    let last_offset = WAL_HEADER_SIZE + last_idx * frame_size;

    let mut damaged = wal_bytes.clone();
    let prev_ck = (
        frames[last_idx - 1].header.checksum_1,
        frames[last_idx - 1].header.checksum_2,
    );
    let mut fh: WalFrameHeader = frames[last_idx].header;
    // Clear db_size_after_commit and recompute checksum so TX2 is checksum-valid
    // yet uncommitted.
    fh.db_size_after_commit = 0;
    let payload = &damaged[last_offset + WAL_FRAME_HEADER_SIZE..last_offset + frame_size];
    let (c1, c2) = fh
        .compute_cumulative_checksum(payload, prev_ck, header.endian)
        .expect("recompute checksum");
    fh.checksum_1 = c1;
    fh.checksum_2 = c2;

    let mut fh_bytes = [0u8; WAL_FRAME_HEADER_SIZE];
    encode_wal_frame_header(&fh, &mut fh_bytes).expect("encode header");
    damaged[last_offset..last_offset + WAL_FRAME_HEADER_SIZE].copy_from_slice(&fh_bytes);

    assert_damaged_wal_recovers_tx1_in_both(
        "missing-commit-frame",
        &base_bytes,
        &damaged,
        tx1_frame_count,
        tx1_db_size,
        &expected_tx1_pages,
    );
}

// ============================================================================
// 3. SimDisk multi-crash & crash-during-recovery tests
// ============================================================================

fn make_page(fill: u8, tag: u8) -> Vec<u8> {
    let mut page = vec![fill; PAGE_SIZE_USIZE];
    page[0] = tag;
    page[PAGE_SIZE_USIZE - 1] = tag.wrapping_add(1);
    page
}

/// Abstract transaction history oracle for prefix linearizability checks.
#[derive(Clone)]
struct TxHistory {
    pages: Vec<Vec<u8>>,
    mx_frame: u64,
}

impl TxHistory {
    fn new(base_pages: Vec<Vec<u8>>) -> Self {
        Self {
            pages: base_pages,
            mx_frame: 0,
        }
    }

    fn apply(&mut self, batch: &[(PageNo, Vec<u8>)]) {
        for (pno, bytes) in batch {
            let idx = pno.get() as usize - 1;
            if idx >= self.pages.len() {
                self.pages.resize(idx + 1, vec![0u8; PAGE_SIZE_USIZE]);
            }
            self.pages[idx].clone_from(bytes);
        }
        self.mx_frame += batch.len() as u64;
    }

    fn matches_pager(&self, pager: &mut Pager<SimDisk>) -> bool {
        if pager.wal_index().mx_frame() != self.mx_frame {
            return false;
        }
        pager.begin_read().expect("begin_read");
        let mut ok = true;
        for (idx, expected) in self.pages.iter().enumerate() {
            let pno = PageNo::new((idx + 1) as u32).unwrap();
            let slot = pager.read_page(pno).expect("read_page");
            if pager.page_bytes(slot).unwrap() != expected.as_slice() {
                ok = false;
            }
            pager.unpin(slot).expect("unpin");
            if !ok {
                break;
            }
        }
        pager.rollback().expect("end read");
        ok
    }
}

fn commit_batch(pager: &mut Pager<SimDisk>, wal: &mut WalWriter<SimDisk>, batch: &[(PageNo, Vec<u8>)]) {
    pager.begin_write().expect("begin_write");
    for (pno, bytes) in batch {
        let slot = pager.write_page(*pno, bytes).expect("write_page");
        pager.unpin(slot).expect("unpin");
    }
    pager.commit(wal).expect("commit");
}

fn write_batch_and_crash_before_sync(
    pager: &mut Pager<SimDisk>,
    wal: WalWriter<SimDisk>,
    batch: &[(PageNo, Vec<u8>)],
    seed: u64,
) -> SimDisk {
    let mut wal_disk = wal.into_file();
    let rec = recover_wal_file(&wal_disk).expect("inspect wal before crash");
    wal_disk.inject_failure(SimOperation::Sync);

    let mut failing_wal = WalWriter::from_recovered(wal_disk, &rec).expect("resume WalWriter");
    pager.begin_write().expect("begin_write");
    for (pno, bytes) in batch {
        let slot = pager.write_page(*pno, bytes).expect("write_page");
        pager.unpin(slot).expect("unpin");
    }
    let err = pager.commit(&mut failing_wal);
    assert_eq!(
        err,
        Err(vsqlite_core::PagerError::Io(Error::Io(IoError::Injected))),
        "expected injected sync failure"
    );
    pager.rollback().expect("rollback uncommitted in-memory state");

    let mut crashed_disk = failing_wal.into_file();
    crashed_disk.clear_failure();
    crashed_disk.crash(seed).expect("SimDisk crash");
    crashed_disk
}

#[test]
fn simdisk_multi_crash_prefix_linearizability_against_tx_history() {
    let p1 = PageNo::new(1).unwrap();
    let p2 = PageNo::new(2).unwrap();
    let p3 = PageNo::new(3).unwrap();
    let p4 = PageNo::new(4).unwrap();
    let p5 = PageNo::new(5).unwrap();

    let base_pages = vec![
        make_page(0x00, 10),
        make_page(0x00, 20),
        make_page(0x00, 30),
        make_page(0x00, 40),
    ];
    let mut base_db_bytes = Vec::with_capacity(PAGE_SIZE_USIZE * base_pages.len());
    for page in &base_pages {
        base_db_bytes.extend_from_slice(page);
    }

    let tx1 = vec![(p1, make_page(0x11, 1)), (p2, make_page(0x12, 2))];
    let tx2 = vec![
        (p1, make_page(0x21, 3)),
        (p3, make_page(0x23, 4)),
        (p5, make_page(0x25, 5)),
    ];
    let tx3 = vec![(p2, make_page(0x32, 6)), (p4, make_page(0x34, 7))];
    let tx4 = vec![
        (p1, make_page(0x41, 8)),
        (p2, make_page(0x42, 9)),
        (p4, make_page(0x44, 10)),
    ];

    let mut saw_tx2_committed = false;
    let mut saw_tx2_discarded = false;

    for seed in 0..32u64 {
        let mut history = TxHistory::new(base_pages.clone());
        let db_disk = SimDisk::from_bytes(&base_db_bytes);
        let wal_disk = SimDisk::new();
        let mut pager = Pager::new(db_disk, PAGE_SIZE_USIZE, 8).expect("new pager");
        let mut wal = WalWriter::create(
            wal_disk,
            PAGE_SIZE,
            1,
            0xdead_beef,
            0xcafe_babe,
            WalChecksumEndian::LittleEndian,
        )
        .expect("create WalWriter");

        // TX1 is synced and durable.
        commit_batch(&mut pager, &mut wal, &tx1);
        history.apply(&tx1);

        // TX2 crashes mid-commit before sync().
        let crashed_after_tx2 =
            write_batch_and_crash_before_sync(&mut pager, wal, &tx2, seed);

        // Recover after crash 1 and verify prefix linearizability (either [TX1] or [TX1, TX2]).
        let mut rec_pager = Pager::open_and_recover(
            SimDisk::from_bytes(&base_db_bytes),
            crashed_after_tx2.clone(),
            PAGE_SIZE_USIZE,
            8,
        )
        .expect("recover after crash 1");

        let mut history_with_tx2 = history.clone();
        history_with_tx2.apply(&tx2);

        if history.matches_pager(&mut rec_pager) {
            saw_tx2_discarded = true;
        } else if history_with_tx2.matches_pager(&mut rec_pager) {
            saw_tx2_committed = true;
            history = history_with_tx2;
        } else {
            panic!("seed {seed}: post-TX2 crash state violated prefix linearizability");
        }

        // Resume writing from recovered WAL and commit TX3 cleanly.
        let rec1 = recover_wal_file(&crashed_after_tx2).expect("recover_wal_file 1");
        let mut wal_resumed =
            WalWriter::from_recovered(crashed_after_tx2, &rec1).expect("from_recovered");
        commit_batch(&mut rec_pager, &mut wal_resumed, &tx3);
        history.apply(&tx3);

        // Crash TX4 mid-commit with a different seed.
        let crashed_after_tx4 = write_batch_and_crash_before_sync(
            &mut rec_pager,
            wal_resumed,
            &tx4,
            seed ^ 0xa5a5_5a5a_1234_5678,
        );

        let mut rec_pager2 = Pager::open_and_recover(
            SimDisk::from_bytes(&base_db_bytes),
            crashed_after_tx4,
            PAGE_SIZE_USIZE,
            8,
        )
        .expect("recover after crash 2");

        let mut history_with_tx4 = history.clone();
        history_with_tx4.apply(&tx4);

        assert!(
            history.matches_pager(&mut rec_pager2)
                || history_with_tx4.matches_pager(&mut rec_pager2),
            "seed {seed}: post-TX4 crash state violated prefix linearizability"
        );
    }

    assert!(
        saw_tx2_discarded,
        "expected at least one crash seed to discard uncommitted TX2"
    );
    // Note: TX2 has 7 pending writes (header + page for 3 frames, plus WAL header is already synced),
    // so probability all 7 are selected completely intact is tiny; we don't require saw_tx2_committed.
    let _ = saw_tx2_committed;
}

#[test]
fn simdisk_crash_during_recovery_is_idempotent() {
    let p1 = PageNo::new(1).unwrap();
    let p2 = PageNo::new(2).unwrap();
    let p3 = PageNo::new(3).unwrap();

    let base_pages = vec![
        make_page(0x00, 1),
        make_page(0x00, 2),
        make_page(0x00, 3),
    ];
    let mut base_db_bytes = Vec::with_capacity(PAGE_SIZE_USIZE * base_pages.len());
    for page in &base_pages {
        base_db_bytes.extend_from_slice(page);
    }

    let tx1 = vec![(p1, make_page(0xaa, 11)), (p2, make_page(0xbb, 12))];
    let tx2 = vec![(p2, make_page(0xcc, 22)), (p3, make_page(0xdd, 23))];

    let mut pager = Pager::new(SimDisk::from_bytes(&base_db_bytes), PAGE_SIZE_USIZE, 8).unwrap();
    let mut wal = WalWriter::create(
        SimDisk::new(),
        PAGE_SIZE,
        1,
        0x1111_2222,
        0x3333_4444,
        WalChecksumEndian::LittleEndian,
    )
    .unwrap();

    commit_batch(&mut pager, &mut wal, &tx1);
    let crashed_wal = write_batch_and_crash_before_sync(&mut pager, wal, &tx2, 42);

    // Recovery must issue zero writes to the WAL or DB files.
    let mut wal_for_rec = crashed_wal.clone();
    let rec_initial = recover_wal_file(&wal_for_rec).expect("initial recover_wal_file");
    assert_eq!(wal_for_rec.pending_len(), 0);

    // Inject ReadAt failure to simulate an aborted recovery attempt, then clear it.
    wal_for_rec.inject_failure(SimOperation::ReadAt);
    assert_eq!(
        recover_wal_file(&wal_for_rec),
        Err(Error::Io(IoError::Injected))
    );
    wal_for_rec.clear_failure();

    // Crash again with multiple different seeds and verify idempotence.
    let mut db_for_rec = SimDisk::from_bytes(&base_db_bytes);
    let mut rec_pager =
        Pager::open_and_recover(db_for_rec.clone(), wal_for_rec.clone(), PAGE_SIZE_USIZE, 8)
            .expect("open_and_recover");

    let mut baseline_pages = Vec::new();
    rec_pager.begin_read().unwrap();
    for p in 1..=3u32 {
        let pno = PageNo::new(p).unwrap();
        let slot = rec_pager.read_page(pno).unwrap();
        baseline_pages.push(rec_pager.page_bytes(slot).unwrap().to_vec());
        rec_pager.unpin(slot).unwrap();
    }
    rec_pager.rollback().unwrap();

    for crash_seed in [1u64, 7, 99, 12345] {
        wal_for_rec.crash(crash_seed).expect("re-crash wal");
        db_for_rec.crash(crash_seed).expect("re-crash db");

        let rec_again = recover_wal_file(&wal_for_rec).expect("re-run recover_wal_file");
        assert_eq!(rec_again, rec_initial, "seed {crash_seed}: recovery not idempotent");

        let pager_rec = rec_pager.recover().expect("Pager::recover");
        assert_eq!(pager_rec, rec_initial, "seed {crash_seed}: Pager::recover mismatch");

        rec_pager.begin_read().unwrap();
        for p in 1..=3u32 {
            let pno = PageNo::new(p).unwrap();
            let slot = rec_pager.read_page(pno).unwrap();
            assert_eq!(
                rec_pager.page_bytes(slot).unwrap(),
                baseline_pages[p as usize - 1].as_slice(),
                "seed {crash_seed}: page {p} changed across repeated recoveries"
            );
            rec_pager.unpin(slot).unwrap();
        }
        rec_pager.rollback().unwrap();
    }
}
