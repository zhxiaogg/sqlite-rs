//! Empirical validation tests for `vsqlite_core::btree::freelist` and
//! `vsqlite_core::btree::arena`:
//! 1. Real C `sqlite3` (3.51.0) freelist fixtures (empty, single-trunk, multi-trunk)
//! 2. Randomized allocator traces against a `BTreeSet<u32>` oracle (including
//!    `VecPageStore` trunk rollover and `Pager<PosixFile>` + `PagerPageStore` rollback)
//! 3. Malformed / adversarial freelist corpus (cycles, duplicates, aliasing, OOB,
//!    overflowing `leaf_count`, mismatched totals, fuel exhaustion, `free_page` errors)

use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    alloc_page, decode_header, default_freelist_fuel, encode_trunk_page, free_page,
    freelist_max_leaves, page_count_from_bytes, page_id, validate_freelist, AllocSource, Error,
    FreeOutcome, FreelistPageReader, FreelistPageStore, FreelistState, PageOwnership,
    PageOwnershipMap, PageSliceStore, Pager, PagerPageStore, VecPageStore, SQLITE_HEADER_SIZE,
};
#[cfg(unix)]
use vsqlite_vfs::PosixFile;

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, deterministic xorshift64 PRNG
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-freelist-{prefix}-{pid}-{id}"));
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
        .expect("open stdin")
        .write_all(sql.as_bytes())
        .expect("write sql to sqlite3 stdin");

    let output = child.wait_with_output().expect("wait for sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

fn pid(n: u32) -> vsqlite_core::PageId {
    page_id(n).expect("non-zero PageId")
}

fn write_u32_be(buf: &mut [u8], offset: usize, value: u32) {
    buf[offset..offset + 4].copy_from_slice(&value.to_be_bytes());
}

fn verify_sqlite3_fixture(db_path: &Path) -> (u32, u32, usize) {
    let integrity = run_sqlite3(db_path, "PRAGMA integrity_check;\n");
    assert_eq!(integrity.trim(), "ok", "PRAGMA integrity_check failed");

    let pragma_free: u32 = run_sqlite3(db_path, "PRAGMA freelist_count;\n")
        .trim()
        .parse()
        .expect("parse PRAGMA freelist_count");

    let db_bytes = fs::read(db_path).expect("read sqlite3 db file");
    let hdr = decode_header(&db_bytes[..SQLITE_HEADER_SIZE]).expect("decode db header");
    let page_size = hdr.page_size;
    let usable_size = (page_size - hdr.reserved_space as u32) as usize;
    let page_count =
        page_count_from_bytes(db_bytes.len() as u64, page_size).expect("page_count_from_bytes");
    assert_eq!(
        hdr.database_size_pages, page_count,
        "header database_size_pages mismatch"
    );
    assert_eq!(
        hdr.total_freelist_pages, pragma_free,
        "header total_freelist_pages mismatch with PRAGMA freelist_count"
    );

    let mut store =
        PageSliceStore::new(&db_bytes, page_size as usize, usable_size).expect("PageSliceStore");
    let mut reserved = BTreeSet::new();
    reserved.insert(1);

    let validated = validate_freelist(
        &mut store,
        hdr.first_freelist_trunk_page,
        hdr.total_freelist_pages,
        &reserved,
        default_freelist_fuel(page_count),
    )
    .expect("validate_freelist failed on valid sqlite3 fixture");

    assert_eq!(validated.total_free, pragma_free);
    assert_eq!(validated.all_free.len() as u32, pragma_free);

    let ownership =
        PageOwnershipMap::from_free(page_count, validated.all_free.clone()).expect("from_free");
    assert!(ownership.check_invariant());
    assert!(ownership.is_reserved(pid(1)));
    assert_eq!(ownership.classify(pid(1)), PageOwnership::Reserved);
    assert_eq!(ownership.free().len() as u32, pragma_free);
    assert_eq!(
        ownership.reserved().len() + ownership.free().len(),
        page_count as usize
    );

    (page_count, validated.total_free, validated.trunks.len())
}

// ===========================================================================
// Suite 1: Real C sqlite3 (3.51.0) freelist fixtures
// ===========================================================================

#[test]
fn interop_sqlite3_empty_freelist() {
    let dir = TempDir::new("empty");
    let db_path = dir.path.join("empty.db");

    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 4096;\n\
         PRAGMA auto_vacuum = NONE;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, val TEXT);\n\
         INSERT INTO t VALUES (1, 'hello');\n",
    );

    let (_page_count, total_free, trunk_count) = verify_sqlite3_fixture(&db_path);
    assert_eq!(total_free, 0);
    assert_eq!(trunk_count, 0);
}

#[test]
fn interop_sqlite3_single_trunk_multi_leaf_freelist() {
    let dir = TempDir::new("single-trunk");
    let db_path = dir.path.join("single_trunk.db");

    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 4096;\n\
         PRAGMA auto_vacuum = NONE;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, data BLOB NOT NULL);\n\
         WITH RECURSIVE cnt(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM cnt WHERE x < 40) \
         INSERT INTO t SELECT x, zeroblob(3000) FROM cnt;\n\
         DROP TABLE t;\n",
    );

    let (page_count, total_free, trunk_count) = verify_sqlite3_fixture(&db_path);
    assert!(page_count > 10, "expected multi-page db, got {page_count}");
    assert!(total_free > 1, "expected multiple free pages, got {total_free}");
    assert_eq!(
        trunk_count, 1,
        "expected single-trunk freelist, got {trunk_count}"
    );
}

#[test]
fn interop_sqlite3_multi_trunk_multi_leaf_freelist() {
    let dir = TempDir::new("multi-trunk");
    let db_path = dir.path.join("multi_trunk.db");

    // With page_size = 512, max_leaves <= 126. Inserting 350 rows of 400-byte blobs
    // spans > 350 pages, so DROP TABLE forces C sqlite3 to build >= 2 trunks with leaves.
    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 512;\n\
         PRAGMA auto_vacuum = NONE;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, data BLOB NOT NULL);\n\
         WITH RECURSIVE cnt(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM cnt WHERE x < 350) \
         INSERT INTO t SELECT x, zeroblob(400) FROM cnt;\n\
         DROP TABLE t;\n",
    );

    let (page_count, total_free, trunk_count) = verify_sqlite3_fixture(&db_path);
    assert!(
        page_count > 300,
        "expected > 300 pages for multi-trunk test, got {page_count}"
    );
    assert!(
        total_free > 250,
        "expected > 250 free pages, got {total_free}"
    );
    assert!(
        trunk_count >= 2,
        "expected >= 2 trunks, got {trunk_count} (page_count={page_count}, total_free={total_free})"
    );
}

// ===========================================================================
// Suite 2: Randomized allocator traces against BTreeSet<u32> oracle
// ===========================================================================

#[test]
fn randomized_allocator_trace_matches_btreeset_oracle() {
    // usable_size = 480 => max_leaves = (480 - 8) / 4 = 118.
    let usable_size = 480usize;
    assert_eq!(freelist_max_leaves(usable_size).unwrap(), 118);

    let mut store = VecPageStore::new(1, usable_size).expect("VecPageStore");
    let mut state = FreelistState::new(0, 0, 1);

    let mut live: BTreeSet<u32> = BTreeSet::new();
    live.insert(1);
    let mut free: BTreeSet<u32> = BTreeSet::new();
    let mut rng = Rng::new(0xDEAD_BEEF_CAFE_BABE);

    let mut saw_fresh = false;
    let mut saw_leaf = false;
    let mut saw_trunk = false;

    // Phase A: grow enough live pages (> 260) to guarantee multi-trunk rollover when freed.
    for _ in 0..270 {
        let out = alloc_page(&mut store, &mut state).expect("initial alloc_page");
        assert_eq!(out.source, AllocSource::Fresh);
        saw_fresh = true;
        assert!(live.insert(out.page.get()));
    }

    // Phase B: free 260 pages in pseudo-random order (triggers 3 trunks at max_leaves=118).
    let mut candidates: Vec<u32> = live.iter().copied().filter(|&p| p > 1).collect();
    for i in (1..candidates.len()).rev() {
        let j = rng.next_usize(i + 1);
        candidates.swap(i, j);
    }
    let mut new_trunk_count = 0usize;
    for p in candidates.into_iter().take(260) {
        let outcome = free_page(&mut store, &mut state, pid(p)).expect("bulk free_page");
        if matches!(outcome, FreeOutcome::NewTrunk) {
            new_trunk_count += 1;
        }
        assert!(live.remove(&p));
        assert!(free.insert(p));
    }
    assert!(new_trunk_count >= 3, "expected >= 3 trunk allocations, got {new_trunk_count}");

    let check_invariants =
        |store: &mut VecPageStore, state: &FreelistState, live: &BTreeSet<u32>, free: &BTreeSet<u32>| -> usize {
            assert_eq!(store.page_count(), state.page_count);
            assert_eq!(free.len() as u32, state.total_free);
            assert_eq!(live.len() + free.len(), state.page_count as usize);

            let validated = validate_freelist(
                store,
                state.first_trunk,
                state.total_free,
                live,
                default_freelist_fuel(state.page_count),
            )
            .expect("validate_freelist failed against oracle");

            assert_eq!(validated.all_free, *free);
            assert_eq!(validated.total_free, free.len() as u32);

            let map = PageOwnershipMap::new(state.page_count, live.clone(), free.clone())
                .expect("PageOwnershipMap::new failed");
            assert!(map.check_invariant());
            validated.trunks.len()
        };

    let trunks = check_invariants(&mut store, &state, &live, &free);
    assert!(trunks >= 3, "expected >= 3 trunks in oracle check, got {trunks}");
    let mut saw_multi_trunk = true;

    // Phase C: 400 randomized alloc/free steps, including periodic exhaustion & regrowth.
    for step in 0..400 {
        let do_alloc = if free.is_empty() {
            true
        } else if step % 9 == 0 {
            // Slightly bias toward alloc to eventually drain trunks.
            rng.next_usize(10) < 7
        } else {
            rng.next_usize(2) == 0
        };

        if do_alloc || live.len() <= 1 {
            let out = alloc_page(&mut store, &mut state).expect("alloc_page in trace");
            match out.source {
                AllocSource::Fresh => {
                    saw_fresh = true;
                    assert!(free.is_empty(), "Fresh returned while freelist non-empty");
                }
                AllocSource::Leaf => {
                    saw_leaf = true;
                    assert!(free.remove(&out.page.get()));
                }
                AllocSource::Trunk => {
                    saw_trunk = true;
                    assert!(free.remove(&out.page.get()));
                }
            }
            assert!(live.insert(out.page.get()));
        } else {
            let freeable: Vec<u32> = live.iter().copied().filter(|&p| p > 1).collect();
            let chosen = freeable[rng.next_usize(freeable.len())];
            let _ = free_page(&mut store, &mut state, pid(chosen)).expect("free_page in trace");
            assert!(live.remove(&chosen));
            assert!(free.insert(chosen));
        }

        if step % 25 == 0 || step == 399 {
            let tc = check_invariants(&mut store, &state, &live, &free);
            if tc >= 2 {
                saw_multi_trunk = true;
            }
        }
    }

    // Phase D: completely drain the freelist, verify empty state, then allocate one Fresh page.
    while !free.is_empty() {
        let out = alloc_page(&mut store, &mut state).expect("drain alloc_page");
        match out.source {
            AllocSource::Leaf => saw_leaf = true,
            AllocSource::Trunk => saw_trunk = true,
            AllocSource::Fresh => panic!("unexpected Fresh while draining freelist"),
        }
        assert!(free.remove(&out.page.get()));
        assert!(live.insert(out.page.get()));
    }
    assert_eq!(state.first_trunk, 0);
    assert_eq!(state.total_free, 0);
    check_invariants(&mut store, &state, &live, &free);

    let extra = alloc_page(&mut store, &mut state).expect("post-drain Fresh alloc");
    assert_eq!(extra.source, AllocSource::Fresh);
    assert!(live.insert(extra.page.get()));
    check_invariants(&mut store, &state, &live, &free);

    assert!(saw_fresh, "trace did not exercise Fresh allocation");
    assert!(saw_leaf, "trace did not exercise Leaf allocation");
    assert!(saw_trunk, "trace did not exercise Trunk allocation");
    assert!(saw_multi_trunk, "trace did not exercise multi-trunk freelist");
}

#[cfg(unix)]
#[test]
fn pager_page_store_rollback_preserves_original_freelist() {
    let dir = TempDir::new("pager-rollback");
    let db_path = dir.path.join("rollback.db");

    // Create a real SQLite3 DB with a populated freelist via C sqlite3.
    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 512;\n\
         PRAGMA auto_vacuum = NONE;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, data BLOB NOT NULL);\n\
         WITH RECURSIVE cnt(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM cnt WHERE x < 30) \
         INSERT INTO t SELECT x, zeroblob(400) FROM cnt;\n\
         DROP TABLE t;\n",
    );

    let initial_bytes = fs::read(&db_path).expect("read initial db");
    let hdr = decode_header(&initial_bytes[..SQLITE_HEADER_SIZE]).expect("decode header");
    let page_size = hdr.page_size as usize;
    let usable_size = (hdr.page_size - hdr.reserved_space as u32) as usize;
    let initial_page_count =
        page_count_from_bytes(initial_bytes.len() as u64, hdr.page_size).unwrap();
    let initial_first_trunk = hdr.first_freelist_trunk_page;
    let initial_total_free = hdr.total_freelist_pages;
    assert!(initial_first_trunk != 0 && initial_total_free > 5);

    let mut reserved = BTreeSet::new();
    reserved.insert(1);

    // Baseline validation directly from the file bytes.
    let mut slice_store = PageSliceStore::new(&initial_bytes, page_size, usable_size).unwrap();
    let baseline = validate_freelist(
        &mut slice_store,
        initial_first_trunk,
        initial_total_free,
        &reserved,
        default_freelist_fuel(initial_page_count),
    )
    .expect("baseline validate_freelist");

    // Open with Pager<PosixFile> and mutate the freelist inside a write transaction.
    let file = PosixFile::open(&db_path).expect("PosixFile::open");
    let mut pager = Pager::new(file, page_size, 64).expect("Pager::new");

    pager.begin_write().expect("begin_write");
    let mut state = FreelistState::new(initial_first_trunk, initial_total_free, initial_page_count);
    let mut mutated_free = baseline.all_free.clone();
    let mut freed_back = Vec::new();
    {
        let mut store =
            PagerPageStore::new(&mut pager, initial_page_count, usable_size).expect("PagerPageStore");

        // Allocate 4 pages from the freelist.
        for _ in 0..4 {
            let out = alloc_page(&mut store, &mut state).expect("tx alloc_page");
            assert!(mutated_free.remove(&out.page.get()));
            freed_back.push(out.page);
        }
        // Extend with a fresh page and free two of the allocated pages back in reverse order.
        let fresh = store.extend_page().expect("extend_page");
        state.page_count = fresh.get();
        free_page(&mut store, &mut state, freed_back[0]).expect("tx free_page 0");
        mutated_free.insert(freed_back[0].get());

        // Confirm the uncommitted view differs from the baseline.
        let dirty_validated = validate_freelist(
            &mut store,
            state.first_trunk,
            state.total_free,
            &reserved,
            default_freelist_fuel(state.page_count),
        )
        .expect("dirty validate_freelist");
        assert_ne!(dirty_validated.all_free, baseline.all_free);
    }

    // Roll back the transaction; all dirty freelist pages must be discarded.
    pager.rollback().expect("pager.rollback");

    // Re-read in a fresh read transaction and verify the original freelist is completely intact.
    pager.begin_read().expect("begin_read after rollback");
    {
        let mut store =
            PagerPageStore::new(&mut pager, initial_page_count, usable_size).expect("PagerPageStore");
        let after = validate_freelist(
            &mut store,
            initial_first_trunk,
            initial_total_free,
            &reserved,
            default_freelist_fuel(initial_page_count),
        )
        .expect("post-rollback validate_freelist");
        assert_eq!(after, baseline);
    }
    pager.rollback().expect("end read tx");
}

// ===========================================================================
// Suite 3: Malformed / adversarial freelist corpus
// ===========================================================================

#[test]
fn adversarial_corrupt_freelist_corpus_returns_corrupt_without_panic() {
    let usable = 512usize;
    let max_leaves = freelist_max_leaves(usable).unwrap();
    let mut reserved = BTreeSet::new();
    reserved.insert(1);

    // Helper to build a fresh 8-page store with usable_size = 512.
    let new_store = || VecPageStore::new(8, usable).expect("VecPageStore");

    // 1. Self-loop trunk cycle (2 -> 2)
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 2, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 1, &reserved, 8),
            Err(Error::Corrupt),
            "self-loop trunk cycle"
        );
    }

    // 2. Multi-trunk cycle (2 -> 3 -> 4 -> 2)
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 3, &[]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(3), &encode_trunk_page(usable, 4, &[]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(4), &encode_trunk_page(usable, 2, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 3, &reserved, 8),
            Err(Error::Corrupt),
            "multi-trunk cycle"
        );
    }

    // 3. Duplicate leaf within same trunk
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[5, 6, 5]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 4, &reserved, 8),
            Err(Error::Corrupt),
            "duplicate leaf within same trunk"
        );
    }

    // 4. Duplicate leaf across different trunks
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 3, &[5]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(3), &encode_trunk_page(usable, 0, &[6, 5]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 4, &reserved, 8),
            Err(Error::Corrupt),
            "duplicate leaf across trunks"
        );
    }

    // 5a. Trunk/leaf aliasing: trunk listed as leaf on itself
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[2]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "trunk listed as leaf on itself"
        );
    }

    // 5b. Trunk/leaf aliasing: trunk listed as leaf on another trunk
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 3, &[3]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(3), &encode_trunk_page(usable, 0, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "next trunk listed as leaf on previous trunk"
        );
    }

    // 6a. Reserved page aliasing: page 1 as trunk
    {
        let mut s = new_store();
        assert_eq!(
            validate_freelist(&mut s, 1, 1, &reserved, 8),
            Err(Error::Corrupt),
            "page 1 as trunk"
        );
    }

    // 6b. Reserved page aliasing: page 1 as leaf
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[1]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "page 1 as leaf"
        );
    }

    // 6c. Reserved page aliasing: another reserved page (7) as trunk and as leaf
    {
        let mut res_extra = reserved.clone();
        res_extra.insert(7);
        let mut s = new_store();
        s.write_page_bytes(pid(7), &encode_trunk_page(usable, 0, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 7, 1, &res_extra, 8),
            Err(Error::Corrupt),
            "reserved page 7 as trunk"
        );
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[7]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &res_extra, 8),
            Err(Error::Corrupt),
            "reserved page 7 as leaf"
        );
    }

    // 7. Page 0 as leaf
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[0]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "page 0 as leaf"
        );
    }

    // 8a. Out-of-bounds trunk ID (> page_count)
    {
        let mut s = new_store();
        assert_eq!(
            validate_freelist(&mut s, 9, 1, &reserved, 8),
            Err(Error::Corrupt),
            "OOB first_trunk"
        );
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 9, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "OOB next_trunk"
        );
    }

    // 8b. Out-of-bounds leaf ID (> page_count)
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[9]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "OOB leaf"
        );
    }

    // 9. Overflowing leaf_count (max_leaves + 1 and u32::MAX)
    for &bad_count in &[max_leaves + 1, u32::MAX] {
        let mut s = new_store();
        let mut raw = vec![0u8; usable];
        write_u32_be(&mut raw, 0, 0);
        write_u32_be(&mut raw, 4, bad_count);
        s.write_page_bytes(pid(2), &raw).unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 1, &reserved, 8),
            Err(Error::Corrupt),
            "overflowing leaf_count={bad_count}"
        );
    }

    // 10. Mismatched expected_total (non-zero when first_trunk == 0, zero when first_trunk != 0)
    {
        let mut s = new_store();
        assert_eq!(
            validate_freelist(&mut s, 0, 1, &reserved, 8),
            Err(Error::Corrupt),
            "non-zero expected_total with first_trunk == 0"
        );
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut s, 2, 0, &reserved, 8),
            Err(Error::Corrupt),
            "zero expected_total with first_trunk != 0"
        );
        assert_eq!(
            validate_freelist(&mut s, 2, 2, &reserved, 8),
            Err(Error::Corrupt),
            "wrong expected_total with first_trunk != 0"
        );
    }

    // 11. Exhausted fuel on valid multi-trunk chain
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 3, &[4]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(3), &encode_trunk_page(usable, 5, &[6]).unwrap())
            .unwrap();
        s.write_page_bytes(pid(5), &encode_trunk_page(usable, 0, &[]).unwrap())
            .unwrap();
        // Succeeds with fuel == 3, fails with fuel == 2.
        assert!(validate_freelist(&mut s, 2, 5, &reserved, 3).is_ok());
        assert_eq!(
            validate_freelist(&mut s, 2, 5, &reserved, 2),
            Err(Error::Corrupt),
            "exhausted fuel on valid 3-trunk chain"
        );
    }

    // 12. free_page rejects page 1, OOB page, and already-head trunk page
    {
        let mut s = new_store();
        s.write_page_bytes(pid(2), &encode_trunk_page(usable, 0, &[3]).unwrap())
            .unwrap();
        let mut state = FreelistState::new(2, 2, 8);
        let original_state = state;

        assert_eq!(free_page(&mut s, &mut state, pid(1)), Err(Error::Corrupt));
        assert_eq!(state, original_state);

        assert_eq!(free_page(&mut s, &mut state, pid(9)), Err(Error::Corrupt));
        assert_eq!(state, original_state);

        assert_eq!(free_page(&mut s, &mut state, pid(2)), Err(Error::Corrupt));
        assert_eq!(state, original_state);
    }
}
