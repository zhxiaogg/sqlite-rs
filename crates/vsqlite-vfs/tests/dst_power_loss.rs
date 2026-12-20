//! Deterministic Simulation Testing (DST) harness for `vsqlite-core` WAL +
//! checkpointing on [`SimDisk`] under arbitrary power-loss cuts.
//!
//! Defaults to 10,000 seeded runs (`VSQLITE_DST_RUNS` to override the run count,
//! `VSQLITE_DST_SEED` to reproduce a single failing seed deterministically).

use std::cell::RefCell;
use std::rc::Rc;

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    encode_wal_header, recover_wal_file, CheckpointMode, Error, IoError, PageNo, Pager, PagerError,
    TxMode, WalChecksumEndian, WalHeader, WalWriter, WAL_HEADER_SIZE,
};
use vsqlite_vfs::sim::SimOperation;
use vsqlite_vfs::SimDisk;

const PAGE_SIZE: usize = 512;
const MAX_PAGES: u32 = 6;
const CACHE_CAPACITY: usize = 8;
const DEFAULT_RUNS: u64 = 10_000;

/// Shared handle to a [`SimDisk`] so [`Pager`], [`WalWriter`], and the DST
/// fault-injection harness can operate on the same simulated disk.
#[derive(Clone, Debug)]
struct SharedSimDisk(Rc<RefCell<SimDisk>>);

impl SharedSimDisk {
    fn new() -> Self {
        Self(Rc::new(RefCell::new(SimDisk::new())))
    }

    fn with_bytes(bytes: Vec<u8>) -> Self {
        Self(Rc::new(RefCell::new(SimDisk::with_bytes(bytes))))
    }

    fn inject_failure(&self, op: SimOperation) {
        self.0.borrow_mut().inject_failure(op);
    }

    fn clear_failure(&self) {
        self.0.borrow_mut().clear_failure();
    }

    fn crash(&self, seed: u64) -> Result<(), Error> {
        self.0.borrow_mut().crash(seed)
    }

    fn is_synced(&self) -> bool {
        self.0.borrow().is_synced()
    }

    fn pending_len(&self) -> usize {
        self.0.borrow().pending_len()
    }

    fn clone_snapshot(&self) -> SimDisk {
        self.0.borrow().clone()
    }
}

impl DiskFile for SharedSimDisk {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error> {
        self.0.borrow().read_at(offset, buf)
    }

    fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        self.0.borrow_mut().write_at(offset, bytes)
    }

    fn sync(&mut self) -> Result<(), Error> {
        self.0.borrow_mut().sync()
    }

    fn file_size(&self) -> Result<u64, Error> {
        self.0.borrow().file_size()
    }

    fn truncate(&mut self, len: u64) -> Result<(), Error> {
        self.0.borrow_mut().truncate(len)
    }
}

/// Deterministic SplitMix64 PRNG for reproducible simulation schedules.
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, upper: u64) -> u64 {
        if upper <= 1 {
            0
        } else {
            self.next_u64() % upper
        }
    }

    fn range_u32(&mut self, low: u32, high_exclusive: u32) -> u32 {
        low + self.below(u64::from(high_exclusive - low)) as u32
    }

    fn bool_with_percent(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

/// Reference oracle modeling the exact linearizable logical database state.
#[derive(Clone, Debug, PartialEq, Eq)]
struct LogicalDb {
    pages: Vec<Vec<u8>>,
}

impl LogicalDb {
    fn new(initial_pages: u32, seed: u64) -> Self {
        let mut pages = Vec::with_capacity(initial_pages as usize);
        for p in 1..=initial_pages {
            pages.push(make_page_bytes(seed, 0, p, 0));
        }
        Self { pages }
    }

    fn db_pages(&self) -> u32 {
        self.pages.len() as u32
    }

    fn get(&self, page_no: PageNo) -> &[u8] {
        &self.pages[(page_no.get() - 1) as usize]
    }

    fn set(&mut self, page_no: PageNo, bytes: Vec<u8>) {
        assert_eq!(bytes.len(), PAGE_SIZE);
        let idx = (page_no.get() - 1) as usize;
        if idx == self.pages.len() {
            self.pages.push(bytes);
        } else {
            assert!(
                idx < self.pages.len(),
                "non-contiguous page growth: page {} > len {}",
                page_no.get(),
                self.pages.len()
            );
            self.pages[idx] = bytes;
        }
    }

    fn to_db_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.pages.len() * PAGE_SIZE);
        for page in &self.pages {
            out.extend_from_slice(page);
        }
        out
    }
}

#[derive(Default, Debug)]
struct DstStats {
    seeds: u64,
    reads_verified: u64,
    writes: u64,
    commits_ok: u64,
    commits_crash_rolled_back: u64,
    commits_crash_persisted: u64,
    rollbacks: u64,
    checkpoints_ok_passive: u64,
    checkpoints_ok_full: u64,
    checkpoints_crash_phase1: u64,
    checkpoints_crash_phase2: u64,
    checkpoints_crash_phase3: u64,
    torn_wal_headers_recovered: u64,
}

fn page_no(n: u32) -> PageNo {
    PageNo::new(n).expect("non-zero page number")
}

/// Deterministic 512-byte page payload where every byte depends on
/// `(seed, step, page_no, generation)` so any torn or stale byte is detected.
fn make_page_bytes(seed: u64, step: u32, page_num: u32, generation: u32) -> Vec<u8> {
    let mut buf = vec![0u8; PAGE_SIZE];
    let tag = seed
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(u64::from(step) << 32)
        .wrapping_add(u64::from(page_num) << 16)
        .wrapping_add(u64::from(generation));
    buf[0..8].copy_from_slice(&tag.to_le_bytes());
    let base = (tag ^ (tag >> 32)) as u8;
    let stride = ((page_num as u8).wrapping_mul(29) | 1).wrapping_add(generation as u8);
    for (i, byte) in buf[8..].iter_mut().enumerate() {
        *byte = base.wrapping_add((i as u8).wrapping_mul(stride));
    }
    buf
}

fn read_all_pages(
    pager: &mut Pager<SharedSimDisk>,
    db_disk: &SharedSimDisk,
    wal_disk: &SharedSimDisk,
) -> LogicalDb {
    let recovery = recover_wal_file(wal_disk).expect("recover_wal_file");
    let logical_pages = if recovery.mx_frame > 0 {
        recovery.db_size
    } else {
        let db_bytes = db_disk.file_size().expect("db file_size");
        assert_eq!(
            db_bytes % PAGE_SIZE as u64,
            0,
            "db file size {db_bytes} not a multiple of page size when WAL has no committed frames"
        );
        (db_bytes / PAGE_SIZE as u64) as u32
    };

    assert_eq!(pager.mode(), TxMode::Idle);
    pager.begin_read().expect("begin_read");
    let mut pages = Vec::with_capacity(logical_pages as usize);
    for p in 1..=logical_pages {
        let slot = pager.read_page(page_no(p)).expect("read_page");
        let bytes = pager.page_bytes(slot).expect("page_bytes").to_vec();
        pager.unpin(slot).expect("unpin");
        pages.push(bytes);
    }
    pager.rollback().expect("end read tx");
    LogicalDb { pages }
}

fn create_or_resume_wal_writer(
    wal_disk: &SharedSimDisk,
    salt_counter: &mut u32,
    ckpt_counter: &mut u32,
    salt_2: u32,
    endian: WalChecksumEndian,
) -> WalWriter<SharedSimDisk> {
    let recovery = recover_wal_file(wal_disk).expect("recover_wal_file");
    if let Some(hdr) = recovery.header {
        // Keep monotonic counters strictly ahead of any recovered WAL header so
        // a later fresh WAL creation never collides with stale frame salts.
        if hdr.salt_1 >= *salt_counter {
            *salt_counter = hdr.salt_1.wrapping_add(1);
        }
        if hdr.checkpoint_seq >= *ckpt_counter {
            *ckpt_counter = hdr.checkpoint_seq.wrapping_add(1);
        }
        WalWriter::from_recovered(wal_disk.clone(), &recovery).expect("WalWriter::from_recovered")
    } else {
        let s1 = *salt_counter;
        *salt_counter = salt_counter.wrapping_add(1);
        let cseq = *ckpt_counter;
        *ckpt_counter = ckpt_counter.wrapping_add(1);
        WalWriter::create(
            wal_disk.clone(),
            PAGE_SIZE as u32,
            cseq,
            s1,
            salt_2,
            endian,
        )
        .expect("WalWriter::create")
    }
}

#[allow(clippy::too_many_arguments)]
fn recover_and_verify(
    seed: u64,
    step: u32,
    phase: &str,
    db_disk: &SharedSimDisk,
    wal_disk: &SharedSimDisk,
    acked_oracle: &LogicalDb,
    in_flight_oracle: Option<&LogicalDb>,
    salt_counter: &mut u32,
    ckpt_counter: &mut u32,
    salt_2: u32,
    endian: WalChecksumEndian,
) -> (Pager<SharedSimDisk>, WalWriter<SharedSimDisk>, LogicalDb, bool) {
    let mut rec_pager = Pager::open_and_recover(
        db_disk.clone(),
        wal_disk.clone(),
        PAGE_SIZE,
        CACHE_CAPACITY,
    )
    .unwrap_or_else(|e| {
        panic!("seed={seed} step={step} phase={phase}: open_and_recover failed: {e:?}")
    });

    let first_recovery = recover_wal_file(wal_disk).expect("recover_wal_file");
    let recovered_db = read_all_pages(&mut rec_pager, db_disk, wal_disk);

    let matches_acked = recovered_db == *acked_oracle;
    let matches_in_flight = in_flight_oracle.is_some_and(|inf| recovered_db == *inf);

    assert!(
        matches_acked || matches_in_flight,
        "seed={seed} step={step} phase={phase}: crash refinement violation! \
         recovered {} pages (acked={} pages, in_flight={:?} pages); \
         reproduce with VSQLITE_DST_SEED={seed}",
        recovered_db.db_pages(),
        acked_oracle.db_pages(),
        in_flight_oracle.map(LogicalDb::db_pages),
    );

    // Verify recovery idempotence: re-running `Pager::recover()` must produce
    // the exact same WalRecovery metadata and logical database image.
    let second_recovery = rec_pager.recover().unwrap_or_else(|e| {
        panic!("seed={seed} step={step} phase={phase}: idempotent recover() failed: {e:?}")
    });
    assert_eq!(
        second_recovery, first_recovery,
        "seed={seed} step={step} phase={phase}: WalRecovery not idempotent"
    );
    let idempotent_db = read_all_pages(&mut rec_pager, db_disk, wal_disk);
    assert_eq!(
        idempotent_db, recovered_db,
        "seed={seed} step={step} phase={phase}: recovered LogicalDb not idempotent"
    );

    // Also verify a fresh `Pager::open_and_recover` on cloned disk snapshots.
    let mut fresh_pager = Pager::open_and_recover(
        db_disk.clone_snapshot(),
        wal_disk.clone_snapshot(),
        PAGE_SIZE,
        CACHE_CAPACITY,
    )
    .expect("fresh open_and_recover");
    fresh_pager.begin_read().expect("fresh begin_read");
    for p in 1..=recovered_db.db_pages() {
        let slot = fresh_pager.read_page(page_no(p)).expect("fresh read_page");
        assert_eq!(
            fresh_pager.page_bytes(slot).expect("fresh page_bytes"),
            recovered_db.get(page_no(p)),
            "seed={seed} step={step} phase={phase}: fresh open_and_recover mismatch on page {p}"
        );
        fresh_pager.unpin(slot).expect("fresh unpin");
    }
    fresh_pager.rollback().expect("fresh end read");

    let persisted_in_flight = matches_in_flight && !matches_acked;
    let wal_writer =
        create_or_resume_wal_writer(wal_disk, salt_counter, ckpt_counter, salt_2, endian);

    (rec_pager, wal_writer, recovered_db, persisted_in_flight)
}

fn run_seed(seed: u64, stats: &mut DstStats) {
    stats.seeds += 1;
    let mut rng = Rng::new(seed ^ 0xA5A5_5A5A_1234_5678);

    let initial_pages = rng.range_u32(1, 5); // 1..=4 initial pages
    let mut acked_oracle = LogicalDb::new(initial_pages, seed);
    let db_disk = SharedSimDisk::with_bytes(acked_oracle.to_db_bytes());
    let wal_disk = SharedSimDisk::new();

    let endian = if seed & 1 == 0 {
        WalChecksumEndian::LittleEndian
    } else {
        WalChecksumEndian::BigEndian
    };
    let mut salt_counter: u32 = ((rng.next_u64() as u32) & 0x0FFF_FFFF).wrapping_add(1);
    let mut ckpt_counter: u32 = (rng.next_u64() as u32) & 0x00FF_FFFF;
    let salt_2: u32 = (rng.next_u64() as u32) | 1;

    let mut pager = Pager::open_and_recover(
        db_disk.clone(),
        wal_disk.clone(),
        PAGE_SIZE,
        CACHE_CAPACITY,
    )
    .expect("initial open_and_recover");
    let mut wal_writer =
        create_or_resume_wal_writer(&wal_disk, &mut salt_counter, &mut ckpt_counter, salt_2, endian);

    let num_ops = rng.range_u32(8, 16); // 8..=15 operations per seed
    let mut generation: u32 = 1;

    for step in 0..num_ops {
        let action = rng.below(100);

        if action < 18 {
            // --- BEGIN READ -> READ 1..=3 pages -> end read ---
            pager.begin_read().expect("begin_read");
            let read_count = rng.range_u32(1, 4);
            for _ in 0..read_count {
                let p = rng.range_u32(1, acked_oracle.db_pages() + 1);
                let slot = pager.read_page(page_no(p)).expect("read_page in read tx");
                assert_eq!(
                    pager.page_bytes(slot).expect("page_bytes"),
                    acked_oracle.get(page_no(p)),
                    "seed={seed} step={step}: read tx mismatch on page {p}"
                );
                pager.unpin(slot).expect("unpin");
                stats.reads_verified += 1;
            }
            pager.rollback().expect("end read tx");
        } else if action < 68 {
            // --- WRITE transaction (optionally upgraded from READ) ---
            if rng.bool_with_percent(30) {
                pager.begin_read().expect("begin_read before upgrade");
                let p = rng.range_u32(1, acked_oracle.db_pages() + 1);
                let slot = pager.read_page(page_no(p)).expect("read before upgrade");
                assert_eq!(
                    pager.page_bytes(slot).expect("page_bytes"),
                    acked_oracle.get(page_no(p)),
                    "seed={seed} step={step}: pre-upgrade read mismatch on page {p}"
                );
                pager.unpin(slot).expect("unpin");
                stats.reads_verified += 1;
            }
            pager.begin_write().expect("begin_write");

            let mut tx_oracle = acked_oracle.clone();
            let write_count = rng.range_u32(1, 4); // 1..=3 writes per tx
            for _ in 0..write_count {
                // Occasionally grow the database by 1 contiguous page up to MAX_PAGES.
                let grow = tx_oracle.db_pages() < MAX_PAGES && rng.bool_with_percent(25);
                let p = if grow {
                    tx_oracle.db_pages() + 1
                } else {
                    rng.range_u32(1, tx_oracle.db_pages() + 1)
                };
                generation = generation.wrapping_add(1);
                let new_bytes = make_page_bytes(seed, step, p, generation);
                let slot = pager
                    .write_page(page_no(p), &new_bytes)
                    .expect("write_page");
                assert_eq!(
                    pager.page_bytes(slot).expect("page_bytes after write"),
                    new_bytes.as_slice()
                );
                pager.unpin(slot).expect("unpin written slot");
                tx_oracle.set(page_no(p), new_bytes);
                stats.writes += 1;
            }

            // Verify read-your-writes + committed visibility inside the active write tx.
            let verify_p = rng.range_u32(1, tx_oracle.db_pages() + 1);
            let slot = pager
                .read_page(page_no(verify_p))
                .expect("read_page in write tx");
            assert_eq!(
                pager.page_bytes(slot).expect("page_bytes in write tx"),
                tx_oracle.get(page_no(verify_p)),
                "seed={seed} step={step}: read-your-writes mismatch on page {verify_p}"
            );
            pager.unpin(slot).expect("unpin");
            stats.reads_verified += 1;

            let outcome = rng.below(100);
            if outcome < 20 {
                // --- ROLLBACK ---
                pager.rollback().expect("rollback write tx");
                stats.rollbacks += 1;

                // Verify dirty pages were discarded and oracle is unchanged.
                pager.begin_read().expect("begin_read after rollback");
                let check_p = rng.range_u32(1, acked_oracle.db_pages() + 1);
                let slot = pager
                    .read_page(page_no(check_p))
                    .expect("read after rollback");
                assert_eq!(
                    pager.page_bytes(slot).expect("page_bytes after rollback"),
                    acked_oracle.get(page_no(check_p)),
                    "seed={seed} step={step}: post-rollback mismatch on page {check_p}"
                );
                pager.unpin(slot).expect("unpin");
                pager.rollback().expect("end read after rollback");
                stats.reads_verified += 1;
            } else if outcome < 52 {
                // --- MID-COMMIT POWER-LOSS CUT ---
                // Buffer frames via WalWriter::commit_frames, fail at sync(),
                // then crash wal_disk with a deterministic seed.
                wal_disk.inject_failure(SimOperation::Sync);
                let commit_err = pager.commit(&mut wal_writer);
                assert_eq!(
                    commit_err,
                    Err(PagerError::Io(Error::Io(IoError::Injected))),
                    "seed={seed} step={step}: expected injected sync failure on mid-commit crash"
                );
                wal_disk.clear_failure();

                let crash_seed_wal = rng.next_u64();
                let crash_seed_db = rng.next_u64();
                // ~10% of mid-commit cuts model the classic "all frames reached
                // durable media right before power died, before sync() could ack
                // the caller"; ~90% model arbitrary reordered/torn SimDisk cuts.
                if rng.bool_with_percent(10) {
                    let mut wal_flush = wal_disk.clone();
                    wal_flush.sync().expect("flush before ack loss");
                }
                wal_disk.crash(crash_seed_wal).expect("wal_disk.crash");
                db_disk.crash(crash_seed_db).expect("db_disk.crash");

                let (new_pager, new_writer, recovered_db, persisted) = recover_and_verify(
                    seed,
                    step,
                    "mid-commit",
                    &db_disk,
                    &wal_disk,
                    &acked_oracle,
                    Some(&tx_oracle),
                    &mut salt_counter,
                    &mut ckpt_counter,
                    salt_2,
                    endian,
                );
                pager = new_pager;
                wal_writer = new_writer;
                acked_oracle = recovered_db;
                if persisted {
                    stats.commits_crash_persisted += 1;
                } else {
                    stats.commits_crash_rolled_back += 1;
                }
            } else {
                // --- NORMAL SYNCED COMMIT ---
                pager.commit(&mut wal_writer).expect("normal commit");
                acked_oracle = tx_oracle;
                stats.commits_ok += 1;
                // Keep Pager's in-memory WalIndex synchronized with the newly committed WAL.
                pager.recover().expect("refresh pager wal_index after commit");
            }
        } else {
            // --- CHECKPOINT (Passive or Full; normal or crash at phase 1/2/3) ---
            let mode = if rng.bool_with_percent(50) {
                CheckpointMode::Passive
            } else {
                CheckpointMode::Full
            };
            let has_wal_frames = recover_wal_file(&wal_disk)
                .expect("pre-checkpoint recover_wal_file")
                .mx_frame
                > 0;

            let ckpt_variant = rng.below(100);
            if !has_wal_frames || ckpt_variant < 35 {
                // Normal checkpoint completion.
                pager.checkpoint(mode).expect("normal checkpoint");
                wal_writer = create_or_resume_wal_writer(
                    &wal_disk,
                    &mut salt_counter,
                    &mut ckpt_counter,
                    salt_2,
                    endian,
                );
                match mode {
                    CheckpointMode::Passive => stats.checkpoints_ok_passive += 1,
                    CheckpointMode::Full => stats.checkpoints_ok_full += 1,
                }
                let after = read_all_pages(&mut pager, &db_disk, &wal_disk);
                assert_eq!(
                    after, acked_oracle,
                    "seed={seed} step={step}: post-checkpoint logical DB mismatch"
                );
            } else if ckpt_variant < 57 {
                // Phase 1 crash: mid-`.db`-write before `db.sync()`
                // (`db_disk.crash(seed)` while `wal_disk` is untouched).
                db_disk.inject_failure(SimOperation::Sync);
                let err = pager.checkpoint(mode);
                assert_eq!(
                    err,
                    Err(PagerError::Io(Error::Io(IoError::Injected))),
                    "seed={seed} step={step}: expected injected db sync failure in ckpt phase 1"
                );
                db_disk.clear_failure();

                let crash_seed = rng.next_u64();
                db_disk.crash(crash_seed).expect("db_disk.crash phase 1");

                let (new_pager, new_writer, recovered_db, _) = recover_and_verify(
                    seed,
                    step,
                    "checkpoint-phase1-mid-db-write",
                    &db_disk,
                    &wal_disk,
                    &acked_oracle,
                    None,
                    &mut salt_counter,
                    &mut ckpt_counter,
                    salt_2,
                    endian,
                );
                pager = new_pager;
                wal_writer = new_writer;
                acked_oracle = recovered_db;
                stats.checkpoints_crash_phase1 += 1;
            } else if ckpt_variant < 78 {
                // Phase 2 crash: after `db.sync()` completes, before WAL salt bump
                // (`wal_disk` still has old header & frames).
                wal_disk.inject_failure(SimOperation::WriteAt);
                let err = pager.checkpoint(mode);
                assert_eq!(
                    err,
                    Err(PagerError::Io(Error::Io(IoError::Injected))),
                    "seed={seed} step={step}: expected injected wal write failure in ckpt phase 2"
                );
                wal_disk.clear_failure();
                assert!(
                    db_disk.is_synced(),
                    "seed={seed} step={step}: db_disk must be synced before WAL header write"
                );

                let crash_seed_db = rng.next_u64();
                let crash_seed_wal = rng.next_u64();
                db_disk.crash(crash_seed_db).expect("db_disk.crash phase 2");
                wal_disk
                    .crash(crash_seed_wal)
                    .expect("wal_disk.crash phase 2");

                let (new_pager, new_writer, recovered_db, _) = recover_and_verify(
                    seed,
                    step,
                    "checkpoint-phase2-after-db-sync",
                    &db_disk,
                    &wal_disk,
                    &acked_oracle,
                    None,
                    &mut salt_counter,
                    &mut ckpt_counter,
                    salt_2,
                    endian,
                );
                pager = new_pager;
                wal_writer = new_writer;
                acked_oracle = recovered_db;
                stats.checkpoints_crash_phase2 += 1;
            } else {
                // Phase 3 crash: mid-WAL-header-write before `wal.sync()`
                // (new 32-byte header buffered at offset 0 on `wal_disk`, then
                // `wal_disk.crash(seed)` to test torn WAL headers!).
                wal_disk.inject_failure(SimOperation::Sync);
                let err = pager.checkpoint(mode);
                assert_eq!(
                    err,
                    Err(PagerError::Io(Error::Io(IoError::Injected))),
                    "seed={seed} step={step}: expected injected wal sync failure in ckpt phase 3"
                );
                wal_disk.clear_failure();
                assert!(
                    db_disk.is_synced(),
                    "seed={seed} step={step}: db_disk must be synced before phase 3"
                );
                assert_eq!(
                    wal_disk.pending_len(),
                    1,
                    "seed={seed} step={step}: expected buffered 32-byte WAL header write"
                );

                let crash_seed = rng.next_u64();
                wal_disk.crash(crash_seed).expect("wal_disk.crash phase 3");
                if recover_wal_file(&wal_disk)
                    .expect("recover_wal_file after phase 3")
                    .header
                    .is_none()
                {
                    stats.torn_wal_headers_recovered += 1;
                }

                let (new_pager, new_writer, recovered_db, _) = recover_and_verify(
                    seed,
                    step,
                    "checkpoint-phase3-torn-wal-header",
                    &db_disk,
                    &wal_disk,
                    &acked_oracle,
                    None,
                    &mut salt_counter,
                    &mut ckpt_counter,
                    salt_2,
                    endian,
                );
                pager = new_pager;
                wal_writer = new_writer;
                acked_oracle = recovered_db;
                stats.checkpoints_crash_phase3 += 1;
            }
        }
    }

    // Final end-of-seed crash-recovery verification.
    let (mut final_pager, _, _, _) = recover_and_verify(
        seed,
        num_ops,
        "end-of-seed",
        &db_disk,
        &wal_disk,
        &acked_oracle,
        None,
        &mut salt_counter,
        &mut ckpt_counter,
        salt_2,
        endian,
    );
    let final_db = read_all_pages(&mut final_pager, &db_disk, &wal_disk);
    assert_eq!(final_db, acked_oracle);
}

#[test]
fn dst_wal_and_checkpoint_power_loss() {
    let mut stats = DstStats::default();

    if let Ok(seed_str) = std::env::var("VSQLITE_DST_SEED") {
        let seed: u64 = seed_str
            .trim()
            .parse()
            .expect("VSQLITE_DST_SEED must be a valid u64");
        run_seed(seed, &mut stats);
        return;
    }

    let runs: u64 = std::env::var("VSQLITE_DST_RUNS")
        .ok()
        .map(|s| {
            s.trim()
                .parse()
                .expect("VSQLITE_DST_RUNS must be a valid u64")
        })
        .unwrap_or(DEFAULT_RUNS);

    for seed in 0..runs {
        run_seed(seed, &mut stats);
    }

    if runs >= 1_000 {
        assert!(stats.reads_verified > 0, "no reads verified");
        assert!(stats.writes > 0, "no writes executed");
        assert!(stats.commits_ok > 0, "no normal commits executed");
        assert!(
            stats.commits_crash_rolled_back > 0,
            "no mid-commit crashes rolled back"
        );
        assert!(
            stats.commits_crash_persisted > 0,
            "no mid-commit crashes persisted intact"
        );
        assert!(stats.rollbacks > 0, "no rollbacks executed");
        assert!(
            stats.checkpoints_ok_passive > 0,
            "no passive checkpoints executed"
        );
        assert!(stats.checkpoints_ok_full > 0, "no full checkpoints executed");
        assert!(
            stats.checkpoints_crash_phase1 > 0,
            "no checkpoint phase-1 crashes executed"
        );
        assert!(
            stats.checkpoints_crash_phase2 > 0,
            "no checkpoint phase-2 crashes executed"
        );
        assert!(
            stats.checkpoints_crash_phase3 > 0,
            "no checkpoint phase-3 crashes executed"
        );
        assert!(
            stats.torn_wal_headers_recovered > 0,
            "no torn WAL headers recovered in checkpoint phase 3"
        );
    }
}

/// Exhaustively tests every byte-prefix cut `0..=32` of a Phase-3 checkpoint
/// WAL header write, verifying exact recovery, idempotence, and clean
/// continuation of subsequent commits and checkpoints.
#[test]
fn targeted_torn_wal_header_every_byte_prefix() {
    for prefix_len in 0..=WAL_HEADER_SIZE {
        let mut oracle = LogicalDb::new(2, 42);
        let db_disk = SharedSimDisk::with_bytes(oracle.to_db_bytes());
        let wal_disk = SharedSimDisk::new();

        let mut pager = Pager::open_and_recover(
            db_disk.clone(),
            wal_disk.clone(),
            PAGE_SIZE,
            CACHE_CAPACITY,
        )
        .expect("open_and_recover");
        let mut wal_writer = WalWriter::create(
            wal_disk.clone(),
            PAGE_SIZE as u32,
            1,
            100,
            0xDEAD_BEEF,
            WalChecksumEndian::LittleEndian,
        )
        .expect("WalWriter::create");

        // Commit a multi-page transaction growing DB from 2 to 3 pages.
        pager.begin_write().expect("begin_write");
        let p1_bytes = make_page_bytes(42, 1, 1, 1);
        let p3_bytes = make_page_bytes(42, 1, 3, 2);
        let s1 = pager.write_page(page_no(1), &p1_bytes).expect("write p1");
        pager.unpin(s1).expect("unpin p1");
        let s3 = pager.write_page(page_no(3), &p3_bytes).expect("write p3");
        pager.unpin(s3).expect("unpin p3");
        pager.commit(&mut wal_writer).expect("commit tx1");
        oracle.set(page_no(1), p1_bytes);
        oracle.set(page_no(3), p3_bytes);

        // Run checkpoint through Phase 2 (`db.sync()` succeeds), halt before WAL write.
        wal_disk.inject_failure(SimOperation::WriteAt);
        let err = pager.checkpoint(CheckpointMode::Full);
        assert_eq!(err, Err(PagerError::Io(Error::Io(IoError::Injected))));
        wal_disk.clear_failure();
        assert!(db_disk.is_synced());

        // Manually persist exactly `prefix_len` bytes of the new WAL header at offset 0.
        let new_header = WalHeader::new(
            WalChecksumEndian::LittleEndian,
            PAGE_SIZE as u32,
            2,
            101,
            0xDEAD_BEEF,
        )
        .expect("WalHeader::new");
        let mut hdr_bytes = [0u8; WAL_HEADER_SIZE];
        encode_wal_header(&new_header, &mut hdr_bytes).expect("encode_wal_header");
        let mut wal_mut = wal_disk.clone();
        wal_mut
            .write_at(0, &hdr_bytes[..prefix_len])
            .expect("write torn header prefix");
        wal_mut.sync().expect("sync torn header prefix");

        // Recover and verify exact oracle match + idempotence.
        let mut salt_counter = 200u32;
        let mut ckpt_counter = 10u32;
        let (mut rec_pager, mut new_writer, recovered_db, _) = recover_and_verify(
            42,
            prefix_len as u32,
            "targeted-torn-wal-header",
            &db_disk,
            &wal_disk,
            &oracle,
            None,
            &mut salt_counter,
            &mut ckpt_counter,
            0xDEAD_BEEF,
            WalChecksumEndian::LittleEndian,
        );
        assert_eq!(recovered_db, oracle);

        // Verify a follow-up write transaction + commit + checkpoint succeed cleanly.
        rec_pager.begin_write().expect("post-tear begin_write");
        let p2_bytes = make_page_bytes(42, 99, 2, prefix_len as u32 + 10);
        let s2 = rec_pager
            .write_page(page_no(2), &p2_bytes)
            .expect("post-tear write p2");
        rec_pager.unpin(s2).expect("unpin p2");
        rec_pager
            .commit(&mut new_writer)
            .expect("post-tear commit");
        oracle.set(page_no(2), p2_bytes);

        rec_pager
            .checkpoint(CheckpointMode::Full)
            .expect("post-tear checkpoint");
        let final_db = read_all_pages(&mut rec_pager, &db_disk, &wal_disk);
        assert_eq!(final_db, oracle);
    }
}
