use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::vfs::{DiskFile, IoError};
use vsqlite_core::{
    decode_committed_prefix, Error, PageNo, Pager, PagerError, TxMode, WalChecksumEndian,
    WalWriter,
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
        let path = std::env::temp_dir().join(format!("vsqlite-wal-commit-{prefix}-{pid}-{id}"));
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

/// Generates a clean base WAL-mode SQLite3 database along with page-image deltas
/// for two subsequent multi-page transactions (TX1 and TX2) produced by upstream `sqlite3`.
fn generate_base_db_and_tx_pages() -> (Vec<u8>, PageBatch, PageBatch) {
    let dir = TempDir::new("ref");
    let base_db = dir.path.join("base.db");
    let ref_db = dir.path.join("ref.db");
    let ref_wal = dir.path.join("ref.db-wal");
    let ref_wal_copy = dir.path.join("captured.wal");

    let init_sql = "\
        PRAGMA page_size = 4096;\n\
        PRAGMA journal_mode = WAL;\n\
        PRAGMA wal_autocheckpoint = 0;\n\
        CREATE TABLE items(id INTEGER PRIMARY KEY, val TEXT);\n\
        INSERT INTO items VALUES (1, 'base');\n\
        PRAGMA wal_checkpoint(TRUNCATE);\n";
    run_sqlite3(&base_db, init_sql);

    let base_bytes = fs::read(&base_db).expect("read clean base db");
    fs::copy(&base_db, &ref_db).expect("copy base db to reference db");

    // Each transaction inserts a payload larger than one 4096-byte page so sqlite3
    // must modify page 1 (change counter / db size) and multiple B-tree/overflow pages.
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

    let ref_wal_bytes = fs::read(&ref_wal_copy).expect("read captured reference .db-wal");
    let (_header, frames) = decode_committed_prefix(&ref_wal_bytes)
        .expect("decode reference WAL")
        .expect("reference WAL must contain a valid header");

    // Split the committed WAL frames into per-transaction batches at commit boundaries.
    let mut txns: Vec<BTreeMap<PageNo, Vec<u8>>> = Vec::new();
    let mut current: BTreeMap<PageNo, Vec<u8>> = BTreeMap::new();
    for frame in frames {
        let page_no = PageNo::new(frame.header.page_number).expect("valid page number");
        current.insert(page_no, frame.page_data);
        if frame.header.db_size_after_commit > 0 {
            txns.push(std::mem::take(&mut current));
        }
    }
    assert!(current.is_empty(), "trailing uncommitted frames in reference WAL");
    assert_eq!(txns.len(), 2, "expected exactly 2 committed transactions in reference WAL");

    let tx1: Vec<(PageNo, Vec<u8>)> = txns[0].iter().map(|(&p, b)| (p, b.clone())).collect();
    let tx2: Vec<(PageNo, Vec<u8>)> = txns[1].iter().map(|(&p, b)| (p, b.clone())).collect();

    assert!(
        tx1.len() >= 2,
        "TX1 must be multi-page, got {} pages",
        tx1.len()
    );
    assert!(
        tx2.len() >= 2,
        "TX2 must be multi-page, got {} pages",
        tx2.len()
    );

    (base_bytes, tx1, tx2)
}

fn verify_sqlite3_interop_with_endian(endian: WalChecksumEndian, label: &str) {
    let (base_bytes, tx1, tx2) = generate_base_db_and_tx_pages();
    let dir = TempDir::new(&format!("interop-{label}"));
    let db_path = dir.path.join("test.db");
    let wal_path = dir.path.join("test.db-wal");
    let shm_path = dir.path.join("test.db-shm");

    fs::write(&db_path, &base_bytes).expect("write clean base db copy");

    let capacity = tx1.len().max(tx2.len()) + 4;
    {
        let db_file = PosixFile::open(&db_path).expect("open db PosixFile");
        let wal_file = PosixFile::open_with(&wal_path, true).expect("create wal PosixFile");
        let mut pager =
            Pager::new(db_file, PAGE_SIZE_USIZE, capacity).expect("create pager");
        let mut wal = WalWriter::create(
            wal_file,
            PAGE_SIZE,
            1,
            0x1234_5678,
            0x9abc_def0,
            endian,
        )
        .expect("create WalWriter");

        // Write TX1 in reverse page order to confirm commit emits deterministic ascending PageNo.
        pager.begin_write().expect("begin TX1");
        let mut tx1_slots = Vec::new();
        for (page_no, bytes) in tx1.iter().rev() {
            let slot = pager.write_page(*page_no, bytes).expect("write TX1 page");
            assert!(pager.cache().slot(slot).unwrap().is_dirty());
            pager.unpin(slot).expect("unpin TX1 page");
            tx1_slots.push(slot);
        }
        pager.commit(&mut wal).expect("commit TX1");
        assert_eq!(pager.mode(), TxMode::Idle);
        for slot in tx1_slots {
            assert!(!pager.cache().slot(slot).unwrap().is_dirty());
        }

        // Write TX2 in reverse page order as well.
        pager.begin_write().expect("begin TX2");
        let mut tx2_slots = Vec::new();
        for (page_no, bytes) in tx2.iter().rev() {
            let slot = pager.write_page(*page_no, bytes).expect("write TX2 page");
            assert!(pager.cache().slot(slot).unwrap().is_dirty());
            pager.unpin(slot).expect("unpin TX2 page");
            tx2_slots.push(slot);
        }
        pager.commit(&mut wal).expect("commit TX2");
        assert_eq!(pager.mode(), TxMode::Idle);
        for slot in tx2_slots {
            assert!(!pager.cache().slot(slot).unwrap().is_dirty());
        }

        assert_eq!(wal.frame_count(), (tx1.len() + tx2.len()) as u64);
    }

    // Verify our generated .db-wal with decode_committed_prefix before sqlite3 touches it.
    let generated_wal = fs::read(&wal_path).expect("read generated .db-wal");
    let (header, decoded_frames) = decode_committed_prefix(&generated_wal)
        .expect("decode generated WAL")
        .expect("generated WAL must have a valid header");

    assert_eq!(header.endian, endian);
    assert_eq!(header.page_size, PAGE_SIZE);
    assert_eq!(decoded_frames.len(), tx1.len() + tx2.len());

    let (tx1_frames, tx2_frames) = decoded_frames.split_at(tx1.len());
    for (idx, (frame, (expected_page, expected_bytes))) in
        tx1_frames.iter().zip(tx1.iter()).enumerate()
    {
        assert_eq!(frame.header.page_number, expected_page.get());
        assert_eq!(&frame.page_data, expected_bytes);
        if idx + 1 < tx1_frames.len() {
            assert_eq!(frame.header.db_size_after_commit, 0);
            assert!(
                frame.header.page_number < tx1_frames[idx + 1].header.page_number,
                "TX1 frames must be strictly ascending by PageNo"
            );
        } else {
            assert!(
                frame.header.db_size_after_commit > 0,
                "TX1 final frame must set db_size_after_commit > 0"
            );
        }
    }
    for (idx, (frame, (expected_page, expected_bytes))) in
        tx2_frames.iter().zip(tx2.iter()).enumerate()
    {
        assert_eq!(frame.header.page_number, expected_page.get());
        assert_eq!(&frame.page_data, expected_bytes);
        if idx + 1 < tx2_frames.len() {
            assert_eq!(frame.header.db_size_after_commit, 0);
            assert!(
                frame.header.page_number < tx2_frames[idx + 1].header.page_number,
                "TX2 frames must be strictly ascending by PageNo"
            );
        } else {
            assert!(
                frame.header.db_size_after_commit > 0,
                "TX2 final frame must set db_size_after_commit > 0"
            );
        }
    }

    // Ensure no stale .db-shm exists when upstream sqlite3 opens the database.
    let _ = fs::remove_file(&shm_path);

    let verify_sql = "\
        PRAGMA integrity_check;\n\
        PRAGMA journal_mode;\n\
        SELECT id, val FROM items ORDER BY id;\n";
    let output = run_sqlite3(&db_path, verify_sql);

    let tx1_val = "tx1-".to_string() + &"a".repeat(5000);
    let tx2_val = "tx2-".to_string() + &"b".repeat(5000);
    let expected = format!(
        "ok\n\
         wal\n\
         1|base-updated-in-tx2\n\
         2|{tx1_val}\n\
         3|tx1-small\n\
         4|{tx2_val}\n"
    );
    assert_eq!(
        output, expected,
        "upstream sqlite3 recovery mismatch for {label}"
    );
}

#[test]
fn sqlite3_interop_little_endian_wal() {
    verify_sqlite3_interop_with_endian(WalChecksumEndian::LittleEndian, "le");
}

#[test]
fn sqlite3_interop_big_endian_wal() {
    verify_sqlite3_interop_with_endian(WalChecksumEndian::BigEndian, "be");
}

fn make_page(fill: u8, tag: u8) -> Vec<u8> {
    let mut page = vec![fill; PAGE_SIZE_USIZE];
    page[0] = tag;
    page[PAGE_SIZE_USIZE - 1] = tag.wrapping_add(1);
    page
}

/// Thin `DiskFile` wrapper around `SimDisk` that fails `write_at` after `fail_after_writes`
/// successful writes, or fails `sync()` when `fail_sync` is true.
struct FaultDisk {
    inner: SimDisk,
    writes_completed: usize,
    fail_after_writes: Option<usize>,
    fail_sync: bool,
}

impl FaultDisk {
    fn new(inner: SimDisk, fail_after_writes: Option<usize>, fail_sync: bool) -> Self {
        Self {
            inner,
            writes_completed: 0,
            fail_after_writes,
            fail_sync,
        }
    }
}

impl DiskFile for FaultDisk {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error> {
        self.inner.read_at(offset, buf)
    }

    fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        if let Some(limit) = self.fail_after_writes {
            if self.writes_completed >= limit {
                return Err(Error::Io(IoError::Injected));
            }
        }
        self.inner.write_at(offset, bytes)?;
        self.writes_completed += 1;
        Ok(())
    }

    fn sync(&mut self) -> Result<(), Error> {
        if self.fail_sync {
            return Err(Error::Io(IoError::Injected));
        }
        self.inner.sync()
    }

    fn file_size(&self) -> Result<u64, Error> {
        self.inner.file_size()
    }

    fn truncate(&mut self, new_len: u64) -> Result<(), Error> {
        self.inner.truncate(new_len)
    }
}

#[test]
fn simdisk_multi_tx_commit_and_io_failure_rollback_safety() {
    let p1 = PageNo::new(1).unwrap();
    let p2 = PageNo::new(2).unwrap();
    let p3 = PageNo::new(3).unwrap();

    let tx1_p1 = make_page(0x11, 1);
    let tx1_p2 = make_page(0x22, 2);
    let tx2_p1 = make_page(0xa1, 11);
    let tx2_p2 = make_page(0xa2, 12);
    let tx2_p3 = make_page(0xa3, 13);

    let mut base_db = Vec::with_capacity(PAGE_SIZE_USIZE * 2);
    base_db.extend_from_slice(&make_page(0x00, 0));
    base_db.extend_from_slice(&make_page(0x00, 0));

    let mut pager = Pager::new(SimDisk::from_bytes(&base_db), PAGE_SIZE_USIZE, 8).unwrap();
    let mut wal = WalWriter::create(
        SimDisk::new(),
        PAGE_SIZE,
        0,
        0xfeed_face,
        0xcafe_babe,
        WalChecksumEndian::LittleEndian,
    )
    .unwrap();

    // Commit TX1 cleanly.
    pager.begin_write().unwrap();
    let s2 = pager.write_page(p2, &tx1_p2).unwrap();
    let s1 = pager.write_page(p1, &tx1_p1).unwrap();
    assert!(pager.cache().slot(s1).unwrap().is_dirty());
    assert!(pager.cache().slot(s2).unwrap().is_dirty());
    pager.unpin(s1).unwrap();
    pager.unpin(s2).unwrap();
    pager.commit(&mut wal).unwrap();

    assert_eq!(pager.mode(), TxMode::Idle);
    assert!(!pager.cache().slot(s1).unwrap().is_dirty());
    assert!(!pager.cache().slot(s2).unwrap().is_dirty());
    assert_eq!(wal.frame_count(), 2);

    let (tx1_header, tx1_frames) = decode_committed_prefix(wal.file().durable_bytes())
        .unwrap()
        .expect("TX1 WAL must have a durable header");
    assert_eq!(tx1_header.page_size, PAGE_SIZE);
    assert_eq!(tx1_frames.len(), 2);
    assert_eq!(tx1_frames[0].header.page_number, 1);
    assert_eq!(tx1_frames[0].header.db_size_after_commit, 0);
    assert_eq!(tx1_frames[0].page_data, tx1_p1);
    assert_eq!(tx1_frames[1].header.page_number, 2);
    assert_eq!(tx1_frames[1].header.db_size_after_commit, 2);
    assert_eq!(tx1_frames[1].page_data, tx1_p2);

    let checksum_after_tx1 = wal.running_checksum();
    let db_size_after_tx1 = wal.last_db_size();

    // Inject WriteAt failure during TX2 commit.
    pager.begin_write().unwrap();
    let s1 = pager.write_page(p1, &tx2_p1).unwrap();
    let s2 = pager.write_page(p2, &tx2_p2).unwrap();
    let s3 = pager.write_page(p3, &tx2_p3).unwrap();
    pager.unpin(s1).unwrap();
    pager.unpin(s2).unwrap();
    pager.unpin(s3).unwrap();

    wal.file_mut().inject_failure(SimOperation::WriteAt);
    let err = pager.commit(&mut wal).unwrap_err();
    assert!(matches!(err, PagerError::Io(Error::Io(IoError::Injected))));
    assert_eq!(pager.mode(), TxMode::Write);
    assert_eq!(wal.frame_count(), 2);
    assert_eq!(wal.running_checksum(), checksum_after_tx1);
    assert_eq!(wal.last_db_size(), db_size_after_tx1);
    wal.file_mut().clear_failure();

    pager.rollback().unwrap();
    assert_eq!(pager.mode(), TxMode::Idle);
    // Old slot handles for newly-allocated p3 are stale after rollback; p1 and p2 are clean.
    assert!(pager.cache().slot(s3).is_none());
    assert!(!pager.cache().slot(s1).unwrap().is_dirty());
    assert!(!pager.cache().slot(s2).unwrap().is_dirty());

    // Confirm cached pages reverted to TX1 values.
    pager.begin_read().unwrap();
    let r1 = pager.read_page(p1).unwrap();
    let r2 = pager.read_page(p2).unwrap();
    assert_eq!(pager.page_bytes(r1).unwrap(), &tx1_p1[..]);
    assert_eq!(pager.page_bytes(r2).unwrap(), &tx1_p2[..]);
    pager.unpin(r1).unwrap();
    pager.unpin(r2).unwrap();
    pager.rollback().unwrap();

    // Inject Sync failure during TX2 commit.
    pager.begin_write().unwrap();
    let s1 = pager.write_page(p1, &tx2_p1).unwrap();
    let s2 = pager.write_page(p2, &tx2_p2).unwrap();
    let s3 = pager.write_page(p3, &tx2_p3).unwrap();
    pager.unpin(s1).unwrap();
    pager.unpin(s2).unwrap();
    pager.unpin(s3).unwrap();

    wal.file_mut().inject_failure(SimOperation::Sync);
    let err = pager.commit(&mut wal).unwrap_err();
    assert!(matches!(err, PagerError::Io(Error::Io(IoError::Injected))));
    assert_eq!(pager.mode(), TxMode::Write);
    assert_eq!(wal.frame_count(), 2);
    assert_eq!(wal.running_checksum(), checksum_after_tx1);
    assert_eq!(wal.last_db_size(), db_size_after_tx1);
    wal.file_mut().clear_failure();

    pager.rollback().unwrap();
    assert_eq!(pager.mode(), TxMode::Idle);
    assert!(pager.cache().slot(s3).is_none());
    assert!(!pager.cache().slot(s1).unwrap().is_dirty());
    assert!(!pager.cache().slot(s2).unwrap().is_dirty());

    // Durable image still contains only TX1.
    let (_h, after_rollback_frames) = decode_committed_prefix(wal.file().durable_bytes())
        .unwrap()
        .expect("durable WAL header");
    assert_eq!(after_rollback_frames, tx1_frames);
}

#[test]
fn simdisk_every_mid_commit_write_step_crashes_atomically_to_tx1() {
    let p1 = PageNo::new(1).unwrap();
    let p2 = PageNo::new(2).unwrap();
    let p3 = PageNo::new(3).unwrap();

    let tx1_p1 = make_page(0x10, 1);
    let tx1_p2 = make_page(0x20, 2);
    let tx2_p1 = make_page(0xb1, 21);
    let tx2_p2 = make_page(0xb2, 22);
    let tx2_p3 = make_page(0xb3, 23);

    let mut base_db = Vec::with_capacity(PAGE_SIZE_USIZE * 2);
    base_db.extend_from_slice(&make_page(0x00, 0));
    base_db.extend_from_slice(&make_page(0x00, 0));

    // Helper: set up a clean post-TX1 disk image and return its expected TX1 committed frames.
    let setup_post_tx1 = || {
        let mut pager = Pager::new(SimDisk::from_bytes(&base_db), PAGE_SIZE_USIZE, 8).unwrap();
        let mut wal = WalWriter::create(
            SimDisk::new(),
            PAGE_SIZE,
            0,
            0x0102_0304,
            0x0506_0708,
            WalChecksumEndian::LittleEndian,
        )
        .unwrap();

        pager.begin_write().unwrap();
        let s1 = pager.write_page(p1, &tx1_p1).unwrap();
        let s2 = pager.write_page(p2, &tx1_p2).unwrap();
        pager.unpin(s1).unwrap();
        pager.unpin(s2).unwrap();
        pager.commit(&mut wal).unwrap();

        (pager, wal)
    };

    // Baseline TX1 committed frames.
    let (_p0, w0) = setup_post_tx1();
    let (_tx1_header, tx1_frames) = decode_committed_prefix(w0.file().durable_bytes())
        .unwrap()
        .expect("TX1 durable header");
    assert_eq!(tx1_frames.len(), 2);

    // TX2 writes 3 dirty pages -> 2 write_at calls per frame (header + payload) = 6 writes.
    let total_writes_in_tx2 = 6usize;

    // Test failing write_at at every step N = 0..=total_writes_in_tx2 (plus failing sync at N = total).
    for fail_after in 0..=total_writes_in_tx2 {
        let mut fault_pager =
            Pager::new(SimDisk::from_bytes(&base_db), PAGE_SIZE_USIZE, 8).unwrap();
        let mut fault_wal = WalWriter::create(
            FaultDisk::new(SimDisk::new(), None, false),
            PAGE_SIZE,
            0,
            0x0102_0304,
            0x0506_0708,
            WalChecksumEndian::LittleEndian,
        )
        .unwrap();

        fault_pager.begin_write().unwrap();
        let s1 = fault_pager.write_page(p1, &tx1_p1).unwrap();
        let s2 = fault_pager.write_page(p2, &tx1_p2).unwrap();
        fault_pager.unpin(s1).unwrap();
        fault_pager.unpin(s2).unwrap();
        fault_pager.commit(&mut fault_wal).unwrap();
        assert!(fault_wal.file().inner.is_synced());

        // Arm the fault injection strictly for TX2.
        fault_wal.file_mut().writes_completed = 0;
        if fail_after < total_writes_in_tx2 {
            fault_wal.file_mut().fail_after_writes = Some(fail_after);
            fault_wal.file_mut().fail_sync = false;
        } else {
            fault_wal.file_mut().fail_after_writes = None;
            fault_wal.file_mut().fail_sync = true;
        }

        fault_pager.begin_write().unwrap();
        let s1 = fault_pager.write_page(p1, &tx2_p1).unwrap();
        let s2 = fault_pager.write_page(p2, &tx2_p2).unwrap();
        let s3 = fault_pager.write_page(p3, &tx2_p3).unwrap();
        fault_pager.unpin(s1).unwrap();
        fault_pager.unpin(s2).unwrap();
        fault_pager.unpin(s3).unwrap();

        let err = fault_pager.commit(&mut fault_wal).unwrap_err();
        assert!(
            matches!(err, PagerError::Io(Error::Io(IoError::Injected))),
            "expected injected I/O error at step {fail_after}"
        );
        assert_eq!(fault_pager.mode(), TxMode::Write);
        assert_eq!(fault_wal.frame_count(), 2);

        // Crash across seeds 0..64 and confirm atomic rollback to TX1.
        for seed in 0u64..64 {
            let mut crashed = fault_wal.file().inner.clone();
            crashed.crash(seed).expect("simulate crash");
            let (_h, recovered) = decode_committed_prefix(crashed.durable_bytes())
                .expect("decode crashed WAL")
                .expect("TX1 header must survive crash");
            assert_eq!(
                recovered, tx1_frames,
                "mid-commit crash at fail_after={fail_after}, seed={seed} must recover exact TX1"
            );
        }
    }

    // Finally, verify crashing *after* TX2's sync() succeeds across seeds 0..32
    // preserves 100% of TX1 + TX2 durably.
    let (mut pager, mut wal) = setup_post_tx1();
    pager.begin_write().unwrap();
    let s1 = pager.write_page(p1, &tx2_p1).unwrap();
    let s2 = pager.write_page(p2, &tx2_p2).unwrap();
    let s3 = pager.write_page(p3, &tx2_p3).unwrap();
    pager.unpin(s1).unwrap();
    pager.unpin(s2).unwrap();
    pager.unpin(s3).unwrap();
    pager.commit(&mut wal).unwrap();
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(wal.frame_count(), 5);

    for seed in 0u64..32 {
        let mut crashed = wal.file().clone();
        crashed.crash(seed).expect("simulate post-sync crash");
        let (_h, recovered) = decode_committed_prefix(crashed.durable_bytes())
            .expect("decode post-sync crashed WAL")
            .expect("WAL header must survive crash");
        assert_eq!(recovered.len(), 5, "seed={seed}: TX1 + TX2 must be durable");
        assert_eq!(&recovered[..2], &tx1_frames[..]);
        assert_eq!(recovered[2].header.page_number, 1);
        assert_eq!(recovered[2].header.db_size_after_commit, 0);
        assert_eq!(recovered[2].page_data, tx2_p1);
        assert_eq!(recovered[3].header.page_number, 2);
        assert_eq!(recovered[3].header.db_size_after_commit, 0);
        assert_eq!(recovered[3].page_data, tx2_p2);
        assert_eq!(recovered[4].header.page_number, 3);
        assert_eq!(recovered[4].header.db_size_after_commit, 3);
        assert_eq!(recovered[4].page_data, tx2_p3);
    }
}
