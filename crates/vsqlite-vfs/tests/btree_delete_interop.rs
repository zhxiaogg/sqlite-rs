//! Empirical validation & differential tests for Phase 2.6 B-Tree deletion
//! (`vsqlite_core::btree::delete`):
//! 1. Long-running randomized mixed insert/delete/lookup/scan/rollback/crash-recovery traces
//!    against a `BTreeMap` oracle for both Table (`0x05`/`0x0D`) and Index (`0x02`/`0x0A`) trees
//!    (`page_size = 512` & `4096`): delete-absent, alternating min/max deletes, cascading merges,
//!    interior & leaf index deletion, root collapse, overflow reclamation, freelist reuse, and
//!    `validate_tree_binary` + `validate_freelist` checks.
//! 2. Transactional rollback error atomicity (`delete_table_tx`, `delete_index_tx_binary`) over
//!    `Pager` + `SimDisk`, including WAL commit, explicit rollback, and crash recovery via
//!    `recover_wal` + `Pager::open_and_recover`.
//! 3. Bidirectional C `sqlite3 3.51.0` interop for Table & Index trees (`page_size = 512` & `4096`):
//!    - C `sqlite3` creates and populates a DB -> `vsqlite` deletes rows (merges, root shrinkage,
//!      overflow reclamation, freelist + page-1 header updates) -> C `sqlite3` verifies
//!      `PRAGMA integrity_check == "ok"`, exact remaining rows, and subsequent reads/writes/deletes.
//!    - `vsqlite` populates and deletes rows -> C `sqlite3` validates `PRAGMA integrity_check == "ok"`
//!      and reads/writes cleanly.
//! 4. Differential malformed-input corpus verifying `delete_table` and `delete_index_binary`
//!    return `Err(Error::Corrupt)` (and never panic) on corrupt pages, cyclic pointers, wrong
//!    page kind, invalid root, mismatched freelist `page_count`, corrupt overflow chains, and
//!    bit-flipped pages.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    alloc_cell, compare_record_binary, decode_header, decode_page, decode_record,
    default_freelist_fuel, delete_index_binary, delete_index_tx_binary, delete_table,
    delete_table_tx, encode_header, encode_interior_index_cell, encode_interior_table_cell,
    encode_page, encode_record, insert_index_binary, insert_index_tx_binary, insert_table,
    insert_table_tx, lookup_index_binary, lookup_table, materialize_cell_payload, parse_cell,
    recover_wal, scan_index_binary, scan_table, validate_freelist, validate_tree_binary,
    BTreePageStore, Error, FreelistPageReader, FreelistState, KeyBound, PageConfig, PageKind,
    PageNo, Pager, PagerPageStore, ParsedCell, RecordValue, SlottedPage, TreeKind, TxMode,
    VecPageStore, WalChecksumEndian, WalWriter,
};
use vsqlite_vfs::SimDisk;

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, deterministic PRNG, store & oracle checks
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-btree-delete-{prefix}-{pid}-{id}"));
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

fn page_no(n: u32) -> PageNo {
    PageNo::new(n).expect("non-zero PageNo")
}

fn to_hex_upper(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn rootpage_of(db_path: &Path, obj_type: &str, name: &str) -> PageNo {
    let out = run_sqlite3(
        db_path,
        &format!(
            "SELECT rootpage FROM sqlite_master WHERE type = '{obj_type}' AND name = '{name}';\n"
        ),
    );
    let raw: u32 = out.trim().parse().expect("parse rootpage integer");
    page_no(raw)
}

/// Deterministic xorshift64 PRNG for reproducible property tests.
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

    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

/// Wrapper implementing `Ord` via SQLite3's binary collation (`compare_record_binary`)
/// so a standard `BTreeMap<IndexKey, Vec<u8>>` acts as an exact oracle.
#[derive(Clone, Debug)]
struct IndexKey(Vec<RecordValue>);

impl PartialEq for IndexKey {
    fn eq(&self, other: &Self) -> bool {
        compare_record_binary(&self.0, &other.0) == std::cmp::Ordering::Equal
    }
}

impl Eq for IndexKey {}

impl PartialOrd for IndexKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IndexKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        compare_record_binary(&self.0, &other.0)
    }
}

fn new_empty_tree_store(page_size: u32, kind: PageKind) -> (VecPageStore, FreelistState, PageNo) {
    let cfg_p1 = PageConfig::new(page_size, 0, true).expect("page 1 config");
    let cfg = PageConfig::new(page_size, 0, false).expect("page config");
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).expect("empty p1");
    let root_page = SlottedPage::new_empty(cfg, kind, None).expect("empty root");
    let pages = vec![
        encode_page(&p1).expect("encode p1"),
        encode_page(&root_page).expect("encode root"),
    ];
    let store = VecPageStore::from_pages(pages, page_size as usize).expect("VecPageStore");
    let freelist = FreelistState::new(0, 0, 2);
    (store, freelist, page_no(2))
}

fn new_dual_tree_image(page_size: u32) -> Vec<u8> {
    let cfg_p1 = PageConfig::new(page_size, 0, true).expect("page 1 config");
    let cfg = PageConfig::new(page_size, 0, false).expect("page config");
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).expect("empty p1");
    let p2 = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).expect("empty table root");
    let p3 = SlottedPage::new_empty(cfg, PageKind::LeafIndex, None).expect("empty index root");
    let mut image = Vec::with_capacity(3 * page_size as usize);
    image.extend_from_slice(&encode_page(&p1).expect("encode p1"));
    image.extend_from_slice(&encode_page(&p2).expect("encode p2"));
    image.extend_from_slice(&encode_page(&p3).expect("encode p3"));
    image
}

fn make_table_payload(tag: u64, size: usize) -> Vec<u8> {
    let fill = (tag % 251) as u8;
    let blob = vec![fill; size];
    encode_record(&[
        RecordValue::Null,
        RecordValue::Text(format!("row-{tag:06}").into_bytes()),
        RecordValue::Blob(blob),
    ])
    .expect("encode table payload")
}

fn assert_table_matches_oracle<S: BTreePageStore + FreelistPageReader>(
    store: &mut S,
    freelist: &FreelistState,
    root: PageNo,
    oracle: &BTreeMap<i64, Vec<u8>>,
    extra_reserved: &[u32],
    ctx: &str,
) -> usize {
    let vt = validate_tree_binary(store, root, TreeKind::Table)
        .unwrap_or_else(|e| panic!("{ctx}: validate_tree_binary failed: {e:?}"));
    assert_eq!(vt.entry_count, oracle.len(), "{ctx}: entry count mismatch");

    let mut reserved: BTreeSet<u32> = BTreeSet::new();
    reserved.insert(1);
    for &p in extra_reserved {
        reserved.insert(p);
    }
    for p in &vt.btree_pages {
        reserved.insert(p.get());
    }
    for p in &vt.overflow_pages {
        reserved.insert(p.get());
    }
    let fuel = default_freelist_fuel(freelist.page_count);
    let vf = validate_freelist(
        store,
        freelist.first_trunk,
        freelist.total_free,
        &reserved,
        fuel,
    )
    .unwrap_or_else(|e| panic!("{ctx}: validate_freelist failed: {e:?}"));
    assert_eq!(vf.total_free, freelist.total_free, "{ctx}: free count mismatch");
    if extra_reserved.is_empty() {
        assert_eq!(
            reserved.len() + vf.total_free as usize,
            freelist.page_count as usize,
            "{ctx}: leaked or double-counted pages (reserved={}, free={}, total={})",
            reserved.len(),
            vf.total_free,
            freelist.page_count
        );
    }

    let scanned = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)
        .unwrap_or_else(|e| panic!("{ctx}: scan_table failed: {e:?}"));
    assert_eq!(scanned.len(), oracle.len(), "{ctx}: scan len mismatch");
    for ((got_id, got_payload), (&exp_id, exp_payload)) in scanned.iter().zip(oracle.iter()) {
        assert_eq!(got_id, &exp_id, "{ctx}: scan rowid mismatch");
        assert_eq!(
            got_payload, exp_payload,
            "{ctx}: scan payload mismatch for {exp_id}"
        );
    }

    for (&id, exp_payload) in oracle {
        let got = lookup_table(store, root, id)
            .unwrap_or_else(|e| panic!("{ctx}: lookup_table({id}) failed: {e:?}"));
        assert_eq!(
            got.as_deref(),
            Some(exp_payload.as_slice()),
            "{ctx}: lookup({id}) mismatch"
        );
    }

    vt.height
}

fn assert_index_matches_oracle<S: BTreePageStore + FreelistPageReader>(
    store: &mut S,
    freelist: &FreelistState,
    root: PageNo,
    oracle: &BTreeMap<IndexKey, Vec<u8>>,
    extra_reserved: &[u32],
    ctx: &str,
) -> usize {
    let vi = validate_tree_binary(store, root, TreeKind::Index)
        .unwrap_or_else(|e| panic!("{ctx}: validate_tree_binary failed: {e:?}"));
    assert_eq!(vi.entry_count, oracle.len(), "{ctx}: index entry count mismatch");

    let mut reserved: BTreeSet<u32> = BTreeSet::new();
    reserved.insert(1);
    for &p in extra_reserved {
        reserved.insert(p);
    }
    for p in &vi.btree_pages {
        reserved.insert(p.get());
    }
    for p in &vi.overflow_pages {
        reserved.insert(p.get());
    }
    let fuel = default_freelist_fuel(freelist.page_count);
    let vf = validate_freelist(
        store,
        freelist.first_trunk,
        freelist.total_free,
        &reserved,
        fuel,
    )
    .unwrap_or_else(|e| panic!("{ctx}: validate_freelist failed: {e:?}"));
    assert_eq!(vf.total_free, freelist.total_free, "{ctx}: free count mismatch");
    if extra_reserved.is_empty() {
        assert_eq!(
            reserved.len() + vf.total_free as usize,
            freelist.page_count as usize,
            "{ctx}: leaked or double-counted index pages (reserved={}, free={}, total={})",
            reserved.len(),
            vf.total_free,
            freelist.page_count
        );
    }

    let scanned = scan_index_binary(store, root, KeyBound::Unbounded, KeyBound::Unbounded)
        .unwrap_or_else(|e| panic!("{ctx}: scan_index_binary failed: {e:?}"));
    assert_eq!(scanned.len(), oracle.len(), "{ctx}: index scan len mismatch");
    for ((_got_vals, got_rec), exp_payload) in scanned.iter().zip(oracle.values()) {
        assert_eq!(got_rec, exp_payload, "{ctx}: index scan record bytes mismatch");
    }

    for (key, exp_payload) in oracle {
        let got = lookup_index_binary(store, root, &key.0)
            .unwrap_or_else(|e| panic!("{ctx}: lookup_index_binary failed: {e:?}"));
        assert_eq!(
            got.as_deref(),
            Some(exp_payload.as_slice()),
            "{ctx}: index lookup mismatch"
        );
    }

    vi.height
}

fn collect_index_locations<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
) -> (Vec<Vec<RecordValue>>, Vec<Vec<RecordValue>>) {
    let ps = store.page_size();
    let res = store.reserved_bytes();
    let usable = (ps - u32::from(res)) as usize;
    let mut interior = Vec::new();
    let mut leaf = Vec::new();
    let mut stack = vec![root.get()];
    let mut seen = BTreeSet::new();

    while let Some(pno) = stack.pop() {
        if !seen.insert(pno) {
            continue;
        }
        let cfg = PageConfig::new(ps, res, pno == 1).expect("cfg");
        let raw = store.read_btree_page(pno).expect("read_btree_page");
        let page = decode_page(cfg, &raw).expect("decode_page");
        for slot in &page.cells {
            let parsed = parse_cell(page.kind, usable, &slot.data).expect("parse_cell");
            if let ParsedCell::InteriorIndex { left_child, .. } = parsed {
                stack.push(left_child);
            }
            let (payload, _) = materialize_cell_payload(store, &parsed).expect("materialize");
            let rec = decode_record(&payload).expect("decode_record");
            if page.kind.is_interior() {
                interior.push(rec);
            } else {
                leaf.push(rec);
            }
        }
        if let Some(rc) = page.right_most_child {
            stack.push(rc);
        }
    }
    (interior, leaf)
}

fn read_db_into_vec_store(db_bytes: &[u8], page_size: u32, reserved_space: u8) -> VecPageStore {
    let ps = page_size as usize;
    let usable = (page_size - u32::from(reserved_space)) as usize;
    assert_eq!(
        db_bytes.len() % ps,
        0,
        "db file length must be multiple of page_size"
    );
    let pages: Vec<Vec<u8>> = db_bytes.chunks_exact(ps).map(|c| c.to_vec()).collect();
    VecPageStore::from_pages(pages, usable).expect("VecPageStore::from_pages")
}

fn write_vec_store_to_bytes(store: &VecPageStore, page_size: u32) -> Vec<u8> {
    let ps = page_size as usize;
    let mut out = Vec::with_capacity(store.pages().len() * ps);
    for p in store.pages() {
        if p.len() == ps {
            out.extend_from_slice(p);
        } else {
            assert!(p.len() < ps, "page buffer larger than page_size");
            out.extend_from_slice(p);
            out.resize(out.len() + (ps - p.len()), 0);
        }
    }
    out
}

fn update_page1_header_and_write(
    db_path: &Path,
    store: &mut VecPageStore,
    hdr: &mut vsqlite_core::DatabaseHeader,
    fl: &FreelistState,
) {
    hdr.database_size_pages = fl.page_count;
    hdr.first_freelist_trunk_page = fl.first_trunk;
    hdr.total_freelist_pages = fl.total_free;
    hdr.file_change_counter = hdr.file_change_counter.wrapping_add(1);
    hdr.version_valid_for = hdr.file_change_counter;

    let mut encoded_hdr = [0u8; 100];
    encode_header(hdr, &mut encoded_hdr).expect("encode_header");
    store.page_mut(1).expect("page 1")[..100].copy_from_slice(&encoded_hdr);
    let updated_bytes = write_vec_store_to_bytes(store, hdr.page_size);
    fs::write(db_path, &updated_bytes).expect("write updated db");
}

// ===========================================================================
// Test 1A: Long-running randomized mixed Table B+Tree delete oracle
// ===========================================================================

#[test]
fn table_btree_randomized_mixed_delete_oracle() {
    for &page_size in &[512u32, 4096u32] {
        // --- Phase A: Build multi-level tree, alternating min/max deletes to empty ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let mut oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();

        let seed_count = if page_size == 512 { 320i64 } else { 420i64 };
        let extremes = [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX];
        for (idx, &rid) in extremes.iter().enumerate() {
            let payload = make_table_payload(900 + idx as u64, 48);
            insert_table(&mut store, &mut fl, root, rid, &payload).expect("extreme insert");
            oracle.insert(rid, payload);
        }
        for i in 10..10 + seed_count {
            let size = if i % 23 == 0 {
                (page_size as usize) * 2 + 19
            } else if page_size == 512 {
                72
            } else {
                130
            };
            let payload = make_table_payload(i as u64, size);
            insert_table(&mut store, &mut fl, root, i, &payload).expect("seed insert");
            oracle.insert(i, payload);
        }

        let initial_height = assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("table PhaseA initial ps={page_size}"),
        );
        let min_h = if page_size == 512 { 2 } else { 1 };
        assert!(
            initial_height >= min_h,
            "ps={page_size}: expected initial height >= {min_h}, got {initial_height}"
        );

        // Delete-absent checks.
        for &absent in &[-999_999i64, 2, 5, 999_999] {
            assert!(!oracle.contains_key(&absent));
            let out = delete_table(&mut store, &mut fl, root, absent).expect("delete absent");
            assert!(!out.deleted);
            assert_eq!(out.pages_freed, 0);
            assert_eq!(out.merges, 0);
        }

        // Alternating min / max deletes down to empty.
        let mut total_merges = 0usize;
        let mut total_shrinks = 0usize;
        let mut total_freed = 0usize;
        let mut take_min = true;
        let mut step = 0usize;
        while !oracle.is_empty() {
            let target = if take_min {
                *oracle.keys().next().unwrap()
            } else {
                *oracle.keys().next_back().unwrap()
            };
            take_min = !take_min;

            let out = delete_table(&mut store, &mut fl, root, target).expect("alt delete");
            assert!(out.deleted, "ps={page_size} step={step} target={target}");
            total_merges += out.merges;
            if out.root_shrunk {
                total_shrinks += 1;
            }
            total_freed += out.pages_freed;
            oracle.remove(&target);

            // Confirm deleted key is absent on lookup.
            assert_eq!(lookup_table(&mut store, root, target).unwrap(), None);

            step += 1;
            if step.is_multiple_of(64) || oracle.is_empty() {
                assert_table_matches_oracle(
                    &mut store,
                    &fl,
                    root,
                    &oracle,
                    &[],
                    &format!("table PhaseA alt-del step={step} ps={page_size}"),
                );
            }
        }

        assert!(total_merges > 0, "ps={page_size}: expected sibling merges");
        assert!(total_shrinks > 0, "ps={page_size}: expected root collapse");
        assert!(total_freed > 0, "ps={page_size}: expected freed pages");
        let empty_h = assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("table PhaseA empty ps={page_size}"),
        );
        assert_eq!(empty_h, 0, "ps={page_size}: empty table tree must collapse to height 0");

        // --- Phase B: Long-running randomized mixed insert/delete/lookup/scan trace ---
        let mut rng = Rng::new(0xA11C_E550_0000_0001 ^ (page_size as u64));
        let mut saw_merge = false;
        let mut saw_shrink = false;
        let mut saw_reclaim = false;
        let mut saw_reuse = false;
        let mut saw_absent = false;
        let mut prev_free = fl.total_free;

        let total_ops = if page_size == 512 { 750u64 } else { 550u64 };
        for op in 0..total_ops {
            let roll = rng.gen_range(100);
            // Bias inserts during first half to grow multi-level tree, then deletes in second half.
            let insert_threshold = if op < total_ops / 2 { 65 } else { 30 };

            if roll < insert_threshold {
                let rid = (rng.gen_range(260) as i64) * 3 - 200;
                let size = match op % 7 {
                    0 => (page_size as usize) * 2 + 13,
                    1 => (page_size as usize) + 27,
                    _ => 24 + rng.gen_range(80),
                };
                let payload = make_table_payload(10_000 + op, size);
                let existed = oracle.contains_key(&rid);
                let out = insert_table(&mut store, &mut fl, root, rid, &payload).expect("mix ins");
                assert_eq!(out.replaced, existed);
                oracle.insert(rid, payload);
            } else if roll < 92 {
                // Delete either an existing key or an absent key.
                let target = if !oracle.is_empty() && rng.gen_range(5) != 0 {
                    let keys: Vec<i64> = oracle.keys().copied().collect();
                    keys[rng.gen_range(keys.len())]
                } else {
                    (rng.gen_range(400) as i64) * 3 + 1 // mostly absent
                };
                let existed = oracle.contains_key(&target);
                let out = delete_table(&mut store, &mut fl, root, target).expect("mix del");
                assert_eq!(out.deleted, existed, "ps={page_size} op={op} target={target}");
                if !existed {
                    saw_absent = true;
                }
                if out.merges > 0 {
                    saw_merge = true;
                }
                if out.root_shrunk {
                    saw_shrink = true;
                }
                oracle.remove(&target);
            } else {
                // Range scan check against oracle.
                let lo = (rng.gen_range(200) as i64) * 3 - 200;
                let hi = lo + (rng.gen_range(120) as i64) * 3;
                let got = scan_table(
                    &mut store,
                    root,
                    KeyBound::Included(lo),
                    KeyBound::Excluded(hi),
                )
                .expect("range scan");
                let exp: Vec<(i64, Vec<u8>)> = oracle
                    .range(lo..hi)
                    .map(|(&k, v)| (k, v.clone()))
                    .collect();
                assert_eq!(got, exp, "ps={page_size} op={op}: range scan mismatch");
            }

            if fl.total_free > prev_free {
                saw_reclaim = true;
            } else if fl.total_free < prev_free {
                saw_reuse = true;
            }
            prev_free = fl.total_free;

            if op % 100 == 99 {
                assert_table_matches_oracle(
                    &mut store,
                    &fl,
                    root,
                    &oracle,
                    &[],
                    &format!("table PhaseB op={op} ps={page_size}"),
                );
            }
        }

        // Drain any remaining keys to guarantee root collapse & full freelist reclaim.
        let remaining: Vec<i64> = oracle.keys().copied().collect();
        for rid in remaining {
            let out = delete_table(&mut store, &mut fl, root, rid).expect("drain del");
            assert!(out.deleted);
            if out.merges > 0 {
                saw_merge = true;
            }
            if out.root_shrunk {
                saw_shrink = true;
            }
            oracle.remove(&rid);
        }

        assert!(saw_absent, "ps={page_size}: expected absent delete");
        assert!(saw_merge, "ps={page_size}: expected merge in mixed trace");
        assert!(saw_shrink, "ps={page_size}: expected root shrink in mixed trace");
        assert!(saw_reclaim, "ps={page_size}: expected freelist reclaim");
        assert!(saw_reuse, "ps={page_size}: expected freelist reuse");

        let final_h = assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("table PhaseB drained ps={page_size}"),
        );
        assert_eq!(final_h, 0);
    }
}

// ===========================================================================
// Test 1B: Long-running randomized mixed Index B-Tree delete oracle
// ===========================================================================

#[test]
fn index_btree_randomized_mixed_delete_oracle() {
    for &page_size in &[512u32, 4096u32] {
        // --- Phase A: Build multi-level Index tree with mixed types + overflow ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        let mut oracle: BTreeMap<IndexKey, Vec<u8>> = BTreeMap::new();
        let mut rng = Rng::new(0xBADC_0FFE_E000_0002 ^ (page_size as u64));

        let seed_count = if page_size == 512 { 380i64 } else { 420i64 };
        for i in 1..=seed_count {
            let k0 = match i % 6 {
                0 => RecordValue::Null,
                1 => RecordValue::Integer(i * 5 - 300),
                2 => RecordValue::Real(((i as f64) * 0.25 - 40.0).to_bits()),
                3 => RecordValue::Text(
                    format!("idx-{:04}-padding-abcdefghijklmnop", (i * 29) % 1000).into_bytes(),
                ),
                4 => RecordValue::Blob(vec![(i % 251) as u8; 36]),
                _ => {
                    if i % 17 == 0 {
                        RecordValue::Blob(vec![(i % 251) as u8; (page_size as usize) + 41])
                    } else {
                        RecordValue::Text(b"dup-prefix".to_vec())
                    }
                }
            };
            let key = vec![k0, RecordValue::Integer(i)];
            let bytes = encode_record(&key).expect("encode seed idx");
            insert_index_binary(&mut store, &mut fl, root, &bytes).expect("seed idx insert");
            oracle.insert(IndexKey(key), bytes);
        }

        let init_h = assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("index PhaseA init ps={page_size}"),
        );
        let min_h = if page_size == 512 { 2 } else { 1 };
        assert!(
            init_h >= min_h,
            "ps={page_size}: expected index height >= {min_h}, got {init_h}"
        );

        // Delete-absent check.
        let absent_key = vec![
            RecordValue::Text(b"does-not-exist".to_vec()),
            RecordValue::Integer(999_999),
        ];
        let abs_out = delete_index_binary(&mut store, &mut fl, root, &absent_key).unwrap();
        assert!(!abs_out.deleted);
        assert_eq!(abs_out.pages_freed, 0);

        // Explicitly delete several interior index keys and leaf index keys first.
        let (interior_keys, leaf_keys) = collect_index_locations(&mut store, root);
        assert!(!interior_keys.is_empty(), "ps={page_size}: expected interior keys");
        assert!(!leaf_keys.is_empty(), "ps={page_size}: expected leaf keys");

        for target in interior_keys.iter().take(6).chain(leaf_keys.iter().take(6)) {
            if oracle.contains_key(&IndexKey(target.clone())) {
                let out = delete_index_binary(&mut store, &mut fl, root, target)
                    .expect("explicit interior/leaf delete");
                assert!(out.deleted);
                oracle.remove(&IndexKey(target.clone()));
            }
        }
        assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("index PhaseA post-interior-leaf ps={page_size}"),
        );

        // Alternating min / max deletes down to empty.
        let mut total_merges = 0usize;
        let mut total_shrinks = 0usize;
        let mut take_min = true;
        let mut step = 0usize;
        while !oracle.is_empty() {
            let target = if take_min {
                oracle.keys().next().unwrap().clone()
            } else {
                oracle.keys().next_back().unwrap().clone()
            };
            take_min = !take_min;

            let out = delete_index_binary(&mut store, &mut fl, root, &target.0)
                .expect("index alt delete");
            assert!(out.deleted);
            total_merges += out.merges;
            if out.root_shrunk {
                total_shrinks += 1;
            }
            oracle.remove(&target);
            assert_eq!(lookup_index_binary(&mut store, root, &target.0).unwrap(), None);

            step += 1;
            if step.is_multiple_of(60) || oracle.is_empty() {
                assert_index_matches_oracle(
                    &mut store,
                    &fl,
                    root,
                    &oracle,
                    &[],
                    &format!("index PhaseA alt-del step={step} ps={page_size}"),
                );
            }
        }

        assert!(total_merges > 0, "ps={page_size}: expected index merges");
        assert!(total_shrinks > 0, "ps={page_size}: expected index root shrink");
        let empty_h = assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            &[],
            &format!("index PhaseA empty ps={page_size}"),
        );
        assert_eq!(empty_h, 0);

        // --- Phase B: Long-running randomized mixed insert/delete/lookup/scan trace ---
        let mut saw_merge = false;
        let mut saw_shrink = false;
        let mut saw_reclaim = false;
        let mut saw_reuse = false;
        let mut prev_free = fl.total_free;

        let total_ops = if page_size == 512 { 600u64 } else { 450u64 };
        for op in 0..total_ops {
            let roll = rng.gen_range(100);
            let insert_threshold = if op < total_ops / 2 { 65 } else { 30 };

            if roll < insert_threshold {
                let rid = (rng.gen_range(220) as i64) + 1;
                let k0 = match op % 6 {
                    0 => RecordValue::Null,
                    1 => RecordValue::Integer((rng.gen_range(60) as i64) - 30),
                    2 => RecordValue::Real(((rng.gen_range(80) as f64) * 0.5 - 20.0).to_bits()),
                    3 => RecordValue::Text(format!("k-{:03}", rng.gen_range(40)).into_bytes()),
                    4 => RecordValue::Blob(vec![(rng.gen_range(250)) as u8; 16 + rng.gen_range(24)]),
                    _ => RecordValue::Blob(vec![(op % 251) as u8; (page_size as usize) + 29]),
                };
                let key = vec![k0, RecordValue::Integer(rid)];
                let bytes = encode_record(&key).expect("encode mix idx");
                let ik = IndexKey(key);
                let existed = oracle.contains_key(&ik);
                let out = insert_index_binary(&mut store, &mut fl, root, &bytes)
                    .expect("mix idx insert");
                assert_eq!(out.replaced, existed);
                oracle.insert(ik, bytes);
            } else if roll < 92 {
                let target = if !oracle.is_empty() && rng.gen_range(5) != 0 {
                    let keys: Vec<IndexKey> = oracle.keys().cloned().collect();
                    keys[rng.gen_range(keys.len())].clone()
                } else {
                    IndexKey(vec![
                        RecordValue::Text(format!("absent-{op}").into_bytes()),
                        RecordValue::Integer(op as i64),
                    ])
                };
                let existed = oracle.contains_key(&target);
                let out = delete_index_binary(&mut store, &mut fl, root, &target.0)
                    .expect("mix idx delete");
                assert_eq!(out.deleted, existed);
                if out.merges > 0 {
                    saw_merge = true;
                }
                if out.root_shrunk {
                    saw_shrink = true;
                }
                oracle.remove(&target);
            } else {
                // Bounded range scan check.
                let lo = vec![RecordValue::Integer(-10)];
                let hi = vec![RecordValue::Text(b"k-020".to_vec())];
                let got = scan_index_binary(
                    &mut store,
                    root,
                    KeyBound::Included(lo.as_slice()),
                    KeyBound::Excluded(hi.as_slice()),
                )
                .expect("index range scan");
                let lo_k = IndexKey(lo);
                let hi_k = IndexKey(hi);
                let exp: Vec<Vec<u8>> = oracle
                    .range(lo_k..hi_k)
                    .map(|(_, v)| v.clone())
                    .collect();
                let got_bytes: Vec<Vec<u8>> = got.into_iter().map(|(_, b)| b).collect();
                assert_eq!(got_bytes, exp, "ps={page_size} op={op}: index range scan mismatch");
            }

            if fl.total_free > prev_free {
                saw_reclaim = true;
            } else if fl.total_free < prev_free {
                saw_reuse = true;
            }
            prev_free = fl.total_free;

            if op % 100 == 99 {
                assert_index_matches_oracle(
                    &mut store,
                    &fl,
                    root,
                    &oracle,
                    &[],
                    &format!("index PhaseB op={op} ps={page_size}"),
                );
            }
        }

        // Drain to empty.
        let remaining: Vec<IndexKey> = oracle.keys().cloned().collect();
        for k in remaining {
            let out = delete_index_binary(&mut store, &mut fl, root, &k.0).expect("drain idx");
            assert!(out.deleted);
            if out.merges > 0 {
                saw_merge = true;
            }
            if out.root_shrunk {
                saw_shrink = true;
            }
            oracle.remove(&k);
        }

        assert!(saw_merge, "ps={page_size}: expected index merge");
        assert!(saw_shrink, "ps={page_size}: expected index root shrink");
        assert!(saw_reclaim, "ps={page_size}: expected index freelist reclaim");
        assert!(saw_reuse, "ps={page_size}: expected index freelist reuse");
        assert_eq!(
            assert_index_matches_oracle(
                &mut store,
                &fl,
                root,
                &oracle,
                &[],
                &format!("index PhaseB drained ps={page_size}"),
            ),
            0
        );
    }
}

// ===========================================================================
// Test 1C: Randomized mixed trace with Pager rollback & WAL crash recovery
// ===========================================================================

#[test]
fn randomized_mixed_trace_with_pager_rollback_and_wal_crash_recovery() {
    let page_size = 512u32;
    let page_size_usize = page_size as usize;
    let table_root = page_no(2);
    let index_root = page_no(3);

    let base_image = new_dual_tree_image(page_size);
    let db_disk = SimDisk::from_bytes(&base_image);
    let wal_disk = SimDisk::new();
    let mut wal = WalWriter::create(
        wal_disk,
        page_size,
        1,
        0x1122_3344,
        0x5566_7788,
        WalChecksumEndian::LittleEndian,
    )
    .expect("create WalWriter");

    let mut pager = Pager::new(db_disk, page_size_usize, 512).expect("create pager");
    let mut fl = FreelistState::new(0, 0, 3);
    let mut table_oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();
    let mut index_oracle: BTreeMap<IndexKey, Vec<u8>> = BTreeMap::new();
    let mut rng = Rng::new(0xC0DE_5AFE_2026_0003);

    let mut commits = 0usize;
    let mut rollbacks = 0usize;
    let mut crash_recoveries = 0usize;

    for step in 0..180u64 {
        let saved_fl = fl;
        let is_table = (step % 2) == 0;
        let do_insert = step < 60 || rng.gen_range(100) < 52;
        let action = rng.gen_range(100); // 0..64 commit, 65..84 rollback, 85..99 crash-recover

        if is_table {
            if do_insert {
                let rid = (rng.gen_range(90) as i64) + 1;
                let size = if step % 9 == 0 {
                    page_size_usize + 37
                } else {
                    44
                };
                let payload = make_table_payload(step + 1, size);
                let out = insert_table_tx(
                    &mut pager,
                    &mut fl,
                    page_size_usize,
                    table_root,
                    rid,
                    &payload,
                )
                .expect("insert_table_tx");
                assert_eq!(out.replaced, table_oracle.contains_key(&rid));

                if action < 65 {
                    pager.commit(&mut wal).expect("commit table insert");
                    table_oracle.insert(rid, payload);
                    commits += 1;
                } else {
                    pager.rollback().expect("rollback table insert");
                    fl = saved_fl;
                    rollbacks += 1;
                }
            } else {
                let target = if !table_oracle.is_empty() && rng.gen_range(4) != 0 {
                    let keys: Vec<i64> = table_oracle.keys().copied().collect();
                    keys[rng.gen_range(keys.len())]
                } else {
                    500 + (step as i64)
                };
                let existed = table_oracle.contains_key(&target);
                let out = delete_table_tx(&mut pager, &mut fl, page_size_usize, table_root, target)
                    .expect("delete_table_tx");
                assert_eq!(out.deleted, existed);

                if action < 65 {
                    pager.commit(&mut wal).expect("commit table delete");
                    table_oracle.remove(&target);
                    commits += 1;
                } else {
                    pager.rollback().expect("rollback table delete");
                    fl = saved_fl;
                    rollbacks += 1;
                }
            }
        } else if do_insert {
            let rid = (rng.gen_range(90) as i64) + 1;
            let key = vec![
                RecordValue::Text(format!("w-{:03}", rid % 35).into_bytes()),
                RecordValue::Integer(rid),
            ];
            let bytes = encode_record(&key).expect("encode idx");
            let ik = IndexKey(key);
            let out = insert_index_tx_binary(
                &mut pager,
                &mut fl,
                page_size_usize,
                index_root,
                &bytes,
            )
            .expect("insert_index_tx_binary");
            assert_eq!(out.replaced, index_oracle.contains_key(&ik));

            if action < 65 {
                pager.commit(&mut wal).expect("commit index insert");
                index_oracle.insert(ik, bytes);
                commits += 1;
            } else {
                pager.rollback().expect("rollback index insert");
                fl = saved_fl;
                rollbacks += 1;
            }
        } else {
            let target = if !index_oracle.is_empty() && rng.gen_range(4) != 0 {
                let keys: Vec<IndexKey> = index_oracle.keys().cloned().collect();
                keys[rng.gen_range(keys.len())].clone()
            } else {
                IndexKey(vec![
                    RecordValue::Text(b"missing".to_vec()),
                    RecordValue::Integer(step as i64),
                ])
            };
            let existed = index_oracle.contains_key(&target);
            let out = delete_index_tx_binary(
                &mut pager,
                &mut fl,
                page_size_usize,
                index_root,
                &target.0,
            )
            .expect("delete_index_tx_binary");
            assert_eq!(out.deleted, existed);

            if action < 65 {
                pager.commit(&mut wal).expect("commit index delete");
                index_oracle.remove(&target);
                commits += 1;
            } else {
                pager.rollback().expect("rollback index delete");
                fl = saved_fl;
                rollbacks += 1;
            }
        }

        // Periodic simulated power-loss crash + WAL recovery check.
        if action >= 85 && commits > 0 {
            // Append an uncommitted/torn trailing fragment to a cloned WAL disk, crash it,
            // and verify `recover_wal` + `Pager::open_and_recover` matches the durable oracle.
            let durable_wal = wal.file().durable_bytes().to_vec();
            let mut crashed_wal = SimDisk::from_bytes(&durable_wal);
            let torn = vec![0xDEu8; 77];
            let end = crashed_wal.file_size().expect("wal size");
            crashed_wal.write_at(end, &torn).expect("append torn bytes");
            crashed_wal.crash(step ^ 0x55AA).expect("crash wal");

            let rec = recover_wal(crashed_wal.durable_bytes());
            assert!(rec.header.is_some(), "step={step}: recovered WAL header missing");

            let rec_db = SimDisk::from_bytes(&base_image);
            let mut rec_pager =
                Pager::open_and_recover(rec_db, crashed_wal, page_size_usize, 512)
                    .expect("open_and_recover");

            rec_pager.begin_read().expect("begin_read");
            {
                let mut store =
                    PagerPageStore::new(&mut rec_pager, fl.page_count, page_size_usize)
                        .expect("PagerPageStore");
                let vt = validate_tree_binary(&mut store, table_root, TreeKind::Table)
                    .expect("recovered table valid");
                let vi = validate_tree_binary(&mut store, index_root, TreeKind::Index)
                    .expect("recovered index valid");
                assert_eq!(vt.entry_count, table_oracle.len());
                assert_eq!(vi.entry_count, index_oracle.len());

                let mut reserved = BTreeSet::new();
                reserved.insert(1);
                for p in vt
                    .btree_pages
                    .iter()
                    .chain(vt.overflow_pages.iter())
                    .chain(vi.btree_pages.iter())
                    .chain(vi.overflow_pages.iter())
                {
                    reserved.insert(p.get());
                }
                let fuel = default_freelist_fuel(fl.page_count);
                let vf = validate_freelist(
                    &mut store,
                    fl.first_trunk,
                    fl.total_free,
                    &reserved,
                    fuel,
                )
                .expect("recovered freelist valid");
                assert_eq!(vf.total_free, fl.total_free);
                assert_eq!(
                    reserved.len() + vf.total_free as usize,
                    fl.page_count as usize,
                    "step={step}: page conservation after crash recovery"
                );

                let scanned_t =
                    scan_table(&mut store, table_root, KeyBound::Unbounded, KeyBound::Unbounded)
                        .expect("recovered scan_table");
                let exp_t: Vec<(i64, Vec<u8>)> =
                    table_oracle.iter().map(|(&k, v)| (k, v.clone())).collect();
                assert_eq!(scanned_t, exp_t, "step={step}: recovered table mismatch");

                let scanned_i = scan_index_binary(
                    &mut store,
                    index_root,
                    KeyBound::Unbounded,
                    KeyBound::Unbounded,
                )
                .expect("recovered scan_index_binary");
                let got_i: Vec<Vec<u8>> = scanned_i.into_iter().map(|(_, b)| b).collect();
                let exp_i: Vec<Vec<u8>> = index_oracle.values().cloned().collect();
                assert_eq!(got_i, exp_i, "step={step}: recovered index mismatch");
            }
            rec_pager.rollback().expect("end read");
            crash_recoveries += 1;
        }
    }

    assert!(commits >= 40, "expected >= 40 commits, got {commits}");
    assert!(rollbacks >= 10, "expected >= 10 rollbacks, got {rollbacks}");
    assert!(
        crash_recoveries >= 5,
        "expected >= 5 crash recoveries, got {crash_recoveries}"
    );
}

// ===========================================================================
// Test 2: Transactional rollback error atomicity & WAL recovery over Pager
// ===========================================================================

#[test]
fn pager_tx_delete_rollback_atomicity_and_wal_recovery() {
    let page_size = 4096usize;
    let page_size_u32 = 4096u32;
    let cfg_p1 = PageConfig::new(page_size_u32, 0, true).unwrap();
    let cfg = PageConfig::new(page_size_u32, 0, false).unwrap();

    // --- Part 1: Error atomicity on corrupt Table & Index trees ---
    //   Page 1: empty placeholder
    //   Page 2: corrupt Table root (InteriorTable whose child loops back to page 2)
    //   Page 3: corrupt Index root (wrong page kind: LeafTable instead of LeafIndex)
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).unwrap();
    let mut p2 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(2)).unwrap();
    let loop_cell = encode_interior_table_cell(2, 100);
    p2 = alloc_cell(&p2, 0, &loop_cell).unwrap();
    let p3 = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).unwrap();

    let mut corrupt_image = Vec::with_capacity(3 * page_size);
    corrupt_image.extend_from_slice(&encode_page(&p1).unwrap());
    corrupt_image.extend_from_slice(&encode_page(&p2).unwrap());
    corrupt_image.extend_from_slice(&encode_page(&p3).unwrap());
    let original_corrupt_image = corrupt_image.clone();

    let disk = SimDisk::from_bytes(&corrupt_image);
    let mut pager = Pager::new(disk, page_size, 32).expect("create pager");
    let mut fl = FreelistState::new(0, 0, 3);
    let initial_fl = fl;

    // 1a. Cyclic table tree: delete_table_tx returns Err(Error::Corrupt) and rolls back.
    let err = delete_table_tx(&mut pager, &mut fl, page_size, page_no(2), 50)
        .expect_err("expected corrupt error on cyclic table tree");
    assert_eq!(err, Error::Corrupt);
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 1b. Wrong page kind on index tree: delete_index_tx_binary returns Err(Error::Corrupt).
    let target_key = vec![RecordValue::Text(b"k".to_vec()), RecordValue::Integer(1)];
    let err = delete_index_tx_binary(&mut pager, &mut fl, page_size, page_no(3), &target_key)
        .expect_err("expected corrupt error on wrong index page kind");
    assert_eq!(err, Error::Corrupt);
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 1c. Out-of-bounds root page number: returns Err(Error::Corrupt) and rolls back.
    let err = delete_table_tx(&mut pager, &mut fl, page_size, page_no(99), 1)
        .expect_err("expected corrupt error on out-of-bounds root");
    assert_eq!(err, Error::Corrupt);
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 1d. Verify every page remains byte-for-byte identical.
    pager.begin_read().unwrap();
    {
        let mut store = PagerPageStore::new(&mut pager, 3, page_size).unwrap();
        for pno in 1..=3u32 {
            let got = store.read_btree_page(pno).unwrap();
            let start = (pno as usize - 1) * page_size;
            let end = start + page_size;
            assert_eq!(
                got,
                &original_corrupt_image[start..end],
                "page {pno} modified after failed delete rollback"
            );
        }
    }
    pager.rollback().unwrap();

    // --- Part 2: WAL commit, explicit rollback, and crash recovery via recover_wal ---
    let base_image = new_dual_tree_image(page_size_u32);
    let table_root = page_no(2);
    let index_root = page_no(3);

    let db_disk = SimDisk::from_bytes(&base_image);
    let wal_disk = SimDisk::new();
    let mut wal = WalWriter::create(
        wal_disk,
        page_size_u32,
        1,
        0xCAFE_BABE,
        0x0102_0304,
        WalChecksumEndian::BigEndian,
    )
    .expect("create WalWriter");
    let mut pager = Pager::new(db_disk, page_size, 256).expect("create pager");
    let mut fl = FreelistState::new(0, 0, 3);

    // Seed 30 rows (including overflow rows) in Table and Index, committing each to WAL.
    for i in 1..=30i64 {
        let size = if i % 6 == 0 { page_size + 77 } else { 40 };
        let t_payload = make_table_payload(i as u64, size);
        insert_table_tx(&mut pager, &mut fl, page_size, table_root, i, &t_payload)
            .expect("seed table tx");
        pager.commit(&mut wal).expect("commit seed table");

        let i_key = vec![
            RecordValue::Text(format!("name-{i:03}").into_bytes()),
            RecordValue::Integer(i),
        ];
        let i_bytes = encode_record(&i_key).unwrap();
        insert_index_tx_binary(&mut pager, &mut fl, page_size, index_root, &i_bytes)
            .expect("seed index tx");
        pager.commit(&mut wal).expect("commit seed index");
    }

    // Commit deletes for rows 1..=10 (includes overflow row 6).
    for i in 1..=10i64 {
        let out = delete_table_tx(&mut pager, &mut fl, page_size, table_root, i)
            .expect("delete_table_tx commit");
        assert!(out.deleted);
        pager.commit(&mut wal).expect("commit table delete");

        let i_key = vec![
            RecordValue::Text(format!("name-{i:03}").into_bytes()),
            RecordValue::Integer(i),
        ];
        let i_out = delete_index_tx_binary(&mut pager, &mut fl, page_size, index_root, &i_key)
            .expect("delete_index_tx_binary commit");
        assert!(i_out.deleted);
        pager.commit(&mut wal).expect("commit index delete");
    }

    let durable_fl = fl;

    // Explicit rollback of deleting row 12 (overflow row) & its index entry.
    let saved_fl = fl;
    let out = delete_table_tx(&mut pager, &mut fl, page_size, table_root, 12)
        .expect("delete_table_tx before rollback");
    assert!(out.deleted);
    pager.rollback().expect("rollback table delete");
    fl = saved_fl;

    let key_12 = vec![
        RecordValue::Text(b"name-012".to_vec()),
        RecordValue::Integer(12),
    ];
    let out = delete_index_tx_binary(&mut pager, &mut fl, page_size, index_root, &key_12)
        .expect("delete_index_tx before rollback");
    assert!(out.deleted);
    pager.rollback().expect("rollback index delete");
    fl = saved_fl;

    // Start an uncommitted delete of row 15 and simulate sudden power loss (never committed).
    let out = delete_table_tx(&mut pager, &mut fl, page_size, table_root, 15)
        .expect("uncommitted delete");
    assert!(out.deleted);
    // Drop pager without committing; append torn trailing frame bytes to WAL and crash it.
    let durable_wal = wal.file().durable_bytes().to_vec();
    let mut crashed_wal = SimDisk::from_bytes(&durable_wal);
    let end = crashed_wal.file_size().unwrap();
    crashed_wal.write_at(end, &[0xAAu8; 128]).unwrap();
    crashed_wal.crash(0xDEAD_BEEF).unwrap();

    // Recover via `recover_wal` and `Pager::open_and_recover`.
    let recovery = recover_wal(crashed_wal.durable_bytes());
    assert!(recovery.header.is_some());
    assert!(recovery.mx_frame > 0);

    let mut rec_pager = Pager::open_and_recover(
        SimDisk::from_bytes(&base_image),
        crashed_wal,
        page_size,
        256,
    )
    .expect("open_and_recover");

    rec_pager.begin_read().unwrap();
    {
        let mut store =
            PagerPageStore::new(&mut rec_pager, durable_fl.page_count, page_size).unwrap();

        // Rows 1..=10 must be deleted; rows 11..=30 (including rolled-back 12 and uncommitted 15)
        // must all be intact!
        for i in 1..=10i64 {
            assert_eq!(lookup_table(&mut store, table_root, i).unwrap(), None);
            let k = vec![
                RecordValue::Text(format!("name-{i:03}").into_bytes()),
                RecordValue::Integer(i),
            ];
            assert_eq!(lookup_index_binary(&mut store, index_root, &k).unwrap(), None);
        }
        for i in 11..=30i64 {
            let size = if i % 6 == 0 { page_size + 77 } else { 40 };
            let exp_t = make_table_payload(i as u64, size);
            assert_eq!(
                lookup_table(&mut store, table_root, i).unwrap().as_deref(),
                Some(exp_t.as_slice()),
                "row {i} missing after WAL recovery"
            );
            let k = vec![
                RecordValue::Text(format!("name-{i:03}").into_bytes()),
                RecordValue::Integer(i),
            ];
            let exp_i = encode_record(&k).unwrap();
            assert_eq!(
                lookup_index_binary(&mut store, index_root, &k)
                    .unwrap()
                    .as_deref(),
                Some(exp_i.as_slice()),
                "index entry {i} missing after WAL recovery"
            );
        }

        let vt = validate_tree_binary(&mut store, table_root, TreeKind::Table).unwrap();
        let vi = validate_tree_binary(&mut store, index_root, TreeKind::Index).unwrap();
        assert_eq!(vt.entry_count, 20);
        assert_eq!(vi.entry_count, 20);

        let mut reserved = BTreeSet::new();
        reserved.insert(1);
        for p in vt
            .btree_pages
            .iter()
            .chain(vt.overflow_pages.iter())
            .chain(vi.btree_pages.iter())
            .chain(vi.overflow_pages.iter())
        {
            reserved.insert(p.get());
        }
        let vf = validate_freelist(
            &mut store,
            durable_fl.first_trunk,
            durable_fl.total_free,
            &reserved,
            default_freelist_fuel(durable_fl.page_count),
        )
        .unwrap();
        assert_eq!(vf.total_free, durable_fl.total_free);
    }
    rec_pager.rollback().unwrap();
}

// ===========================================================================
// Test 3A: Bidirectional C sqlite3 interop (C creates -> vsqlite deletes -> C verifies & mutates)
// ===========================================================================

#[test]
fn bidirectional_sqlite3_interop_delete_from_c_created_db() {
    for &page_size in &[512u32, 4096u32] {
        let dir = TempDir::new(&format!("bidi-c-to-v-ps{page_size}"));
        let db_path = dir.path.join("c_created.db");

        // 1. C sqlite3 creates table + secondary index and inserts enough rows (with overflow)
        //    to produce multi-level Table and Index trees.
        let total_rows = if page_size == 512 { 180i64 } else { 520i64 };
        let mut expected: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        let mut init_sql = format!(
            "PRAGMA page_size = {page_size};\n\
             PRAGMA auto_vacuum = NONE;\n\
             CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT, data BLOB);\n\
             CREATE INDEX idx_items_name ON items(name);\n\
             BEGIN;\n"
        );
        for i in 1..=total_rows {
            let name = format!("row-{:04}-tag", (i * 37) % 1000);
            let data_len = if i % 17 == 0 {
                (page_size as usize) * 2 + 15
            } else {
                48
            };
            let blob = vec![(i % 251) as u8; data_len];
            init_sql.push_str(&format!(
                "INSERT INTO items(id, name, data) VALUES ({i}, '{name}', X'{}');\n",
                to_hex_upper(&blob)
            ));
            expected.insert(i, (name, data_len));
        }
        init_sql.push_str("COMMIT;\n");
        run_sqlite3(&db_path, &init_sql);

        let table_root = rootpage_of(&db_path, "table", "items");
        let index_root = rootpage_of(&db_path, "index", "idx_items_name");

        let db_bytes = fs::read(&db_path).expect("read c-created db");
        let mut hdr = decode_header(&db_bytes[..100]).expect("decode header");
        assert_eq!(hdr.page_size, page_size);

        let mut store = read_db_into_vec_store(&db_bytes, page_size, hdr.reserved_space);
        let mut fl = FreelistState::new(
            hdr.first_freelist_trunk_page,
            hdr.total_freelist_pages,
            store.pages().len() as u32,
        );

        let vt_before = validate_tree_binary(&mut store, table_root, TreeKind::Table)
            .expect("validate c table");
        let vi_before = validate_tree_binary(&mut store, index_root, TreeKind::Index)
            .expect("validate c index");
        assert!(
            vt_before.height >= 1 && vi_before.height >= 1,
            "ps={page_size}: expected multi-level C trees before delete"
        );

        // 2. Delete ~98% of rows using vsqlite (keeping 3 rows so the remaining entries fit
        //    on a single leaf page even at page_size=512, triggering merges, root shrinkage,
        //    overflow reclamation, and freelist updates).
        let keep_step = if page_size == 512 { 60i64 } else { 100i64 };
        let mut table_merges = 0usize;
        let mut index_merges = 0usize;
        let mut table_shrunk = false;
        let mut index_shrunk = false;

        for i in 1..=total_rows {
            if i % keep_step == 0 {
                continue;
            }
            let (name, _) = expected.remove(&i).unwrap();

            let t_out = delete_table(&mut store, &mut fl, table_root, i).expect("delete_table");
            assert!(t_out.deleted);
            table_merges += t_out.merges;
            table_shrunk |= t_out.root_shrunk;

            let idx_key = vec![
                RecordValue::Text(name.into_bytes()),
                RecordValue::Integer(i),
            ];
            let i_out = delete_index_binary(&mut store, &mut fl, index_root, &idx_key)
                .expect("delete_index_binary");
            assert!(i_out.deleted);
            index_merges += i_out.merges;
            index_shrunk |= i_out.root_shrunk;
        }

        assert!(table_merges > 0, "ps={page_size}: expected table merges");
        assert!(index_merges > 0, "ps={page_size}: expected index merges");
        assert!(table_shrunk, "ps={page_size}: expected table root shrinkage");
        assert!(index_shrunk, "ps={page_size}: expected index root shrinkage");
        assert!(fl.total_free > 0, "ps={page_size}: expected non-empty freelist");
        assert!(fl.first_trunk > 0, "ps={page_size}: expected freelist trunk page");

        // 3. Update page 1 DB header and write back to disk.
        update_page1_header_and_write(&db_path, &mut store, &mut hdr, &fl);

        // 4. C sqlite3 runs PRAGMA integrity_check == "ok" and verifies exact remaining rows.
        let check = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check.trim(),
            "ok",
            "ps={page_size}: sqlite3 integrity_check failed after vsqlite deletes: {check}"
        );

        let table_dump = run_sqlite3(
            &db_path,
            "SELECT id, name, length(data) FROM items ORDER BY id;\n",
        );
        let mut got_table: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        for line in table_dump.lines() {
            let parts: Vec<&str> = line.split('|').collect();
            assert_eq!(parts.len(), 3);
            got_table.insert(
                parts[0].parse().unwrap(),
                (parts[1].to_string(), parts[2].parse().unwrap()),
            );
        }
        assert_eq!(got_table, expected, "ps={page_size}: table rows mismatch");

        let index_dump = run_sqlite3(&db_path, "SELECT name, id FROM items ORDER BY name, id;\n");
        let mut exp_idx: Vec<(String, i64)> = expected
            .iter()
            .map(|(&id, (name, _))| (name.clone(), id))
            .collect();
        exp_idx.sort();
        let got_idx: Vec<(String, i64)> = index_dump
            .lines()
            .map(|line| {
                let parts: Vec<&str> = line.split('|').collect();
                assert_eq!(parts.len(), 2);
                (parts[0].to_string(), parts[1].parse().unwrap())
            })
            .collect();
        assert_eq!(got_idx, exp_idx, "ps={page_size}: index rows mismatch");

        // 5. Subsequent C sqlite3 writes/updates/deletes reuse the freelist cleanly.
        let mut mutate_sql = String::from("BEGIN;\n");
        for i in 2000..2040i64 {
            let blob = vec![0x3Cu8; if i % 5 == 0 { page_size as usize + 25 } else { 32 }];
            mutate_sql.push_str(&format!(
                "INSERT INTO items(id, name, data) VALUES ({i}, 'c-new-{i}', X'{}');\n",
                to_hex_upper(&blob)
            ));
        }
        mutate_sql.push_str(&format!(
            "UPDATE items SET name = 'c-upd-first' WHERE id = {keep_step};\n"
        ));
        mutate_sql.push_str(&format!(
            "DELETE FROM items WHERE id IN ({}, 2005, 2010);\n",
            keep_step * 2
        ));
        mutate_sql.push_str("COMMIT;\n");
        run_sqlite3(&db_path, &mutate_sql);

        let check2 = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check2.trim(),
            "ok",
            "ps={page_size}: post-C-mutation integrity_check failed: {check2}"
        );

        let final_bytes = fs::read(&db_path).expect("read final db");
        let final_hdr = decode_header(&final_bytes[..100]).expect("decode final hdr");
        let mut final_store =
            read_db_into_vec_store(&final_bytes, page_size, final_hdr.reserved_space);
        let final_count: usize = run_sqlite3(&db_path, "SELECT COUNT(*) FROM items;\n")
            .trim()
            .parse()
            .unwrap();
        let vt = validate_tree_binary(&mut final_store, table_root, TreeKind::Table)
            .expect("validate final table");
        let vi = validate_tree_binary(&mut final_store, index_root, TreeKind::Index)
            .expect("validate final index");
        assert_eq!(vt.entry_count, final_count);
        assert_eq!(vi.entry_count, final_count);
    }
}

// ===========================================================================
// Test 3B: Bidirectional C sqlite3 interop (vsqlite populates & deletes -> C validates & mutates)
// ===========================================================================

#[test]
fn bidirectional_sqlite3_interop_vsqlite_created_populated_deleted_db() {
    for &page_size in &[512u32, 4096u32] {
        let dir = TempDir::new(&format!("bidi-v-to-c-ps{page_size}"));
        let db_path = dir.path.join("vsqlite_populated.db");

        // Create empty schema via sqlite3, then populate & delete entirely via vsqlite.
        run_sqlite3(
            &db_path,
            &format!(
                "PRAGMA page_size = {page_size};\n\
                 PRAGMA auto_vacuum = NONE;\n\
                 CREATE TABLE records(id INTEGER PRIMARY KEY, label TEXT, body BLOB);\n\
                 CREATE INDEX idx_records_label ON records(label);\n"
            ),
        );

        let table_root = rootpage_of(&db_path, "table", "records");
        let index_root = rootpage_of(&db_path, "index", "idx_records_label");

        let db_bytes = fs::read(&db_path).expect("read empty schema db");
        let mut hdr = decode_header(&db_bytes[..100]).expect("decode header");
        let mut store = read_db_into_vec_store(&db_bytes, page_size, hdr.reserved_space);
        let mut fl = FreelistState::new(
            hdr.first_freelist_trunk_page,
            hdr.total_freelist_pages,
            store.pages().len() as u32,
        );

        let count = if page_size == 512 { 160i64 } else { 460i64 };
        let mut expected: BTreeMap<i64, (String, usize)> = BTreeMap::new();

        // Populate via vsqlite.
        for i in 1..=count {
            let label = format!("vlabel-{:04}", (i * 53) % 1000);
            let body_len = if i % 15 == 0 {
                (page_size as usize) * 2 + 7
            } else {
                56
            };
            let body = vec![(i % 251) as u8; body_len];
            let t_payload = encode_record(&[
                RecordValue::Null,
                RecordValue::Text(label.as_bytes().to_vec()),
                RecordValue::Blob(body),
            ])
            .unwrap();
            insert_table(&mut store, &mut fl, table_root, i, &t_payload).expect("vsqlite ins t");

            let i_payload = encode_record(&[
                RecordValue::Text(label.as_bytes().to_vec()),
                RecordValue::Integer(i),
            ])
            .unwrap();
            insert_index_binary(&mut store, &mut fl, index_root, &i_payload)
                .expect("vsqlite ins i");

            expected.insert(i, (label, body_len));
        }

        // Delete ~85% of rows via vsqlite (including overflow rows) to trigger merges,
        // root collapse, and freelist creation.
        for i in 1..=count {
            if i % 7 == 0 {
                continue;
            }
            let (label, _) = expected.remove(&i).unwrap();
            assert!(
                delete_table(&mut store, &mut fl, table_root, i)
                    .expect("vsqlite del t")
                    .deleted
            );
            let idx_key = vec![
                RecordValue::Text(label.into_bytes()),
                RecordValue::Integer(i),
            ];
            assert!(
                delete_index_binary(&mut store, &mut fl, index_root, &idx_key)
                    .expect("vsqlite del i")
                    .deleted
            );
        }

        assert!(fl.total_free > 0, "ps={page_size}: expected reclaimed freelist pages");
        update_page1_header_and_write(&db_path, &mut store, &mut hdr, &fl);

        // C sqlite3 validates PRAGMA integrity_check == "ok" and exact rows.
        let check = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check.trim(),
            "ok",
            "ps={page_size}: integrity_check failed on vsqlite-populated+deleted db: {check}"
        );

        let dump = run_sqlite3(
            &db_path,
            "SELECT id, label, length(body) FROM records ORDER BY id;\n",
        );
        let mut got: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        for line in dump.lines() {
            let parts: Vec<&str> = line.split('|').collect();
            assert_eq!(parts.len(), 3);
            got.insert(
                parts[0].parse().unwrap(),
                (parts[1].to_string(), parts[2].parse().unwrap()),
            );
        }
        assert_eq!(got, expected, "ps={page_size}: vsqlite->C rows mismatch");

        // C sqlite3 performs reads, inserts, updates, deletes cleanly.
        run_sqlite3(
            &db_path,
            "BEGIN;\n\
             INSERT INTO records(id, label, body) VALUES (9001, 'c-after-v', X'0102030405');\n\
             UPDATE records SET label = 'c-edited' WHERE id = 7;\n\
             DELETE FROM records WHERE id = 14;\n\
             COMMIT;\n",
        );
        let check2 = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check2.trim(),
            "ok",
            "ps={page_size}: integrity_check failed after C writes: {check2}"
        );
    }
}

// ===========================================================================
// Test 4: Differential malformed-input corpus (never panic, returns Err(Corrupt))
// ===========================================================================

#[test]
fn malformed_input_corpus_delete_never_panics_and_returns_corrupt() {
    let page_size = 512u32;
    let cfg_p1 = PageConfig::new(page_size, 0, true).unwrap();
    let cfg = PageConfig::new(page_size, 0, false).unwrap();
    let sample_idx_key = vec![
        RecordValue::Text(b"alpha".to_vec()),
        RecordValue::Integer(1),
    ];

    // 1. Mismatched freelist.page_count (too small and too large).
    {
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        fl.page_count = 1;
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));
        fl.page_count = 99;
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));

        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        fl.page_count = 1;
        assert_eq!(
            delete_index_binary(&mut store, &mut fl, root, &sample_idx_key),
            Err(Error::Corrupt)
        );
        fl.page_count = 99;
        assert_eq!(
            delete_index_binary(&mut store, &mut fl, root, &sample_idx_key),
            Err(Error::Corrupt)
        );
    }

    // 2. Out-of-bounds root page number.
    {
        let (mut store, mut fl, _) = new_empty_tree_store(page_size, PageKind::LeafTable);
        assert_eq!(
            delete_table(&mut store, &mut fl, page_no(5), 1),
            Err(Error::Corrupt)
        );
        assert_eq!(
            delete_index_binary(&mut store, &mut fl, page_no(5), &sample_idx_key),
            Err(Error::Corrupt)
        );
    }

    // 3. Wrong page kind at root & invalid page-type byte.
    {
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));

        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        assert_eq!(
            delete_index_binary(&mut store, &mut fl, root, &sample_idx_key),
            Err(Error::Corrupt)
        );

        // Corrupt page-type byte (0xFF) on root.
        store.page_mut(2).unwrap()[0] = 0xFF;
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));
        assert_eq!(
            delete_index_binary(&mut store, &mut fl, root, &sample_idx_key),
            Err(Error::Corrupt)
        );
    }

    // 4. Cyclic interior pointers (self-loop and 2-node cycle) for both Table & Index.
    {
        // Table self-loop: page 2 -> page 2
        let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).unwrap();
        let mut p2 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(2)).unwrap();
        p2 = alloc_cell(&p2, 0, &encode_interior_table_cell(2, 10)).unwrap();
        let mut store = VecPageStore::from_pages(
            vec![encode_page(&p1).unwrap(), encode_page(&p2).unwrap()],
            page_size as usize,
        )
        .unwrap();
        let mut fl = FreelistState::new(0, 0, 2);
        assert_eq!(delete_table(&mut store, &mut fl, page_no(2), 5), Err(Error::Corrupt));
        assert_eq!(delete_table(&mut store, &mut fl, page_no(2), 50), Err(Error::Corrupt));

        // Table 2-node cycle: page 2 -> page 3 -> page 2
        let mut p2 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(3)).unwrap();
        p2 = alloc_cell(&p2, 0, &encode_interior_table_cell(3, 10)).unwrap();
        let mut p3 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(2)).unwrap();
        p3 = alloc_cell(&p3, 0, &encode_interior_table_cell(2, 10)).unwrap();
        let mut store = VecPageStore::from_pages(
            vec![
                encode_page(&p1).unwrap(),
                encode_page(&p2).unwrap(),
                encode_page(&p3).unwrap(),
            ],
            page_size as usize,
        )
        .unwrap();
        let mut fl = FreelistState::new(0, 0, 3);
        assert_eq!(delete_table(&mut store, &mut fl, page_no(2), 5), Err(Error::Corrupt));

        // Index self-loop: page 2 -> page 2
        let rec_bytes = encode_record(&[
            RecordValue::Text(b"mid".to_vec()),
            RecordValue::Integer(10),
        ])
        .unwrap();
        let mut ip2 = SlottedPage::new_empty(cfg, PageKind::InteriorIndex, Some(2)).unwrap();
        let icell = encode_interior_index_cell(
            page_size as usize,
            2,
            rec_bytes.len() as u64,
            &rec_bytes,
            None,
        )
        .unwrap();
        ip2 = alloc_cell(&ip2, 0, &icell).unwrap();
        let mut istore = VecPageStore::from_pages(
            vec![encode_page(&p1).unwrap(), encode_page(&ip2).unwrap()],
            page_size as usize,
        )
        .unwrap();
        let mut ifl = FreelistState::new(0, 0, 2);
        // Searching left, right, and exact match (predecessor descent hits self-loop!)
        assert_eq!(
            delete_index_binary(&mut istore, &mut ifl, page_no(2), &sample_idx_key),
            Err(Error::Corrupt)
        );
        let right_key = vec![
            RecordValue::Text(b"zzz".to_vec()),
            RecordValue::Integer(99),
        ];
        assert_eq!(
            delete_index_binary(&mut istore, &mut ifl, page_no(2), &right_key),
            Err(Error::Corrupt)
        );
        let mid_key = vec![
            RecordValue::Text(b"mid".to_vec()),
            RecordValue::Integer(10),
        ];
        assert_eq!(
            delete_index_binary(&mut istore, &mut ifl, page_no(2), &mid_key),
            Err(Error::Corrupt)
        );
    }

    // 5. Out-of-bounds child pointers (child == 0 and child > page_count).
    {
        let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).unwrap();
        let mut p2 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(99)).unwrap();
        p2 = alloc_cell(&p2, 0, &encode_interior_table_cell(0, 10)).unwrap();
        let mut store = VecPageStore::from_pages(
            vec![encode_page(&p1).unwrap(), encode_page(&p2).unwrap()],
            page_size as usize,
        )
        .unwrap();
        let mut fl = FreelistState::new(0, 0, 2);
        assert_eq!(delete_table(&mut store, &mut fl, page_no(2), 5), Err(Error::Corrupt));
        assert_eq!(delete_table(&mut store, &mut fl, page_no(2), 20), Err(Error::Corrupt));
    }

    // 6. Corrupt overflow chain pointer on a cell being deleted (out-of-bounds & cyclic).
    {
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let big = make_table_payload(42, (page_size as usize) * 2 + 17);
        insert_table(&mut store, &mut fl, root, 1, &big).unwrap();

        let vt = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert!(vt.overflow_pages.len() >= 2);
        let ov0 = vt.overflow_pages[0].get();

        // Corrupt ov0's next-page pointer to point to itself (overflow cycle).
        store.page_mut(ov0).unwrap()[..4].copy_from_slice(&ov0.to_be_bytes());
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));

        // Corrupt ov0's next-page pointer to out-of-bounds page 9999.
        store.page_mut(ov0).unwrap()[..4].copy_from_slice(&9999u32.to_be_bytes());
        assert_eq!(delete_table(&mut store, &mut fl, root, 1), Err(Error::Corrupt));
    }

    // 7. Corrupt sibling page encountered during underfull leaf merge/redistribution.
    {
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        for i in 1..=24i64 {
            let payload = make_table_payload(i as u64, 72);
            insert_table(&mut store, &mut fl, root, i, &payload).unwrap();
        }
        let vt = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert!(vt.height >= 1 && vt.btree_pages.len() >= 3);

        // Corrupt the rightmost child page with garbage bytes, then delete keys from the
        // leftmost leaf until it becomes underfull and attempts to read its corrupted sibling.
        let root_raw = store.read_btree_page(root.get()).unwrap();
        let root_page = decode_page(cfg, &root_raw).unwrap();
        let rmc = root_page.right_most_child.unwrap();
        store.page_mut(rmc).unwrap().fill(0xFE);

        let mut saw_corrupt = false;
        for i in 1..=24i64 {
            match delete_table(&mut store, &mut fl, root, i) {
                Ok(_) => {}
                Err(Error::Corrupt) => {
                    saw_corrupt = true;
                    break;
                }
                Err(other) => panic!("unexpected error on corrupt sibling: {other:?}"),
            }
        }
        assert!(saw_corrupt, "expected Err(Error::Corrupt) when touching corrupt sibling");
    }

    // 8. Randomized byte-corruption fuzzing over valid multi-level Table & Index stores:
    //    must never panic (always returns Ok or Err).
    {
        let (mut t_store, t_fl, t_root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let mut t_fl_mut = t_fl;
        for i in 1..=45i64 {
            let payload = make_table_payload(i as u64, 64);
            insert_table(&mut t_store, &mut t_fl_mut, t_root, i, &payload).unwrap();
        }
        let base_t_pages: Vec<Vec<u8>> = t_store.pages().to_vec();

        let (mut i_store, i_fl, i_root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        let mut i_fl_mut = i_fl;
        for i in 1..=45i64 {
            let key = vec![
                RecordValue::Text(format!("fuzz-{i:04}").into_bytes()),
                RecordValue::Integer(i),
            ];
            let bytes = encode_record(&key).unwrap();
            insert_index_binary(&mut i_store, &mut i_fl_mut, i_root, &bytes).unwrap();
        }
        let base_i_pages: Vec<Vec<u8>> = i_store.pages().to_vec();

        let mut rng = Rng::new(0xF022_1234_5678_9ABC);
        let mut t_errs = 0usize;
        let mut i_errs = 0usize;

        for trial in 0..80u64 {
            // Mutate random bytes in a clone of the table store (mix of header/pointer flips
            // and arbitrary body flips).
            let mut pages = base_t_pages.clone();
            let p_idx = if trial % 2 == 0 {
                1 // root page
            } else {
                1 + rng.gen_range(pages.len() - 1)
            };
            let off = if trial % 2 == 0 {
                rng.gen_range(24)
            } else {
                rng.gen_range(pages[p_idx].len())
            };
            pages[p_idx][off] ^= 0xFF;
            let mut s = VecPageStore::from_pages(pages, page_size as usize).unwrap();
            let mut fl = t_fl_mut;
            let target = (trial % 45) as i64 + 1;
            if let Err(e) = delete_table(&mut s, &mut fl, t_root, target) {
                assert!(
                    matches!(e, Error::Corrupt | Error::UnexpectedEof),
                    "unexpected table fuzz error: {e:?}"
                );
                t_errs += 1;
            }

            // Mutate random bytes in a clone of the index store.
            let mut ipages = base_i_pages.clone();
            let ip_idx = if trial % 2 == 0 {
                1 // root page
            } else {
                1 + rng.gen_range(ipages.len() - 1)
            };
            let ioff = if trial % 2 == 0 {
                rng.gen_range(24)
            } else {
                rng.gen_range(ipages[ip_idx].len())
            };
            ipages[ip_idx][ioff] ^= 0xFF;
            let mut is = VecPageStore::from_pages(ipages, page_size as usize).unwrap();
            let mut ifl = i_fl_mut;
            let k = vec![
                RecordValue::Text(format!("fuzz-{:04}", (trial % 45) + 1).into_bytes()),
                RecordValue::Integer((trial % 45) as i64 + 1),
            ];
            if let Err(e) = delete_index_binary(&mut is, &mut ifl, i_root, &k) {
                assert!(
                    matches!(e, Error::Corrupt | Error::UnexpectedEof),
                    "unexpected index fuzz error: {e:?}"
                );
                i_errs += 1;
            }
        }
        assert!(t_errs > 0, "expected at least some table byte-flips to return Err");
        assert!(i_errs > 0, "expected at least some index byte-flips to return Err");
    }
}
