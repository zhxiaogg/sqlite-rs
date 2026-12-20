//! Empirical validation tests for `vsqlite_core::btree::overflow`:
//! 1. Real C `sqlite3` (3.51.0) overflow fixtures (table + index cells across local-payload boundaries)
//! 2. Adversarial corrupt overflow graphs (cycles, lassos, OOB, truncation, fuel exhaustion, `build_overflow` errors)
//! 3. Deterministic xorshift64 PRNG round-trip property tests

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    build_overflow, decode_header, decode_page, default_overflow_fuel, encode_leaf_index_cell,
    encode_leaf_table_cell, inline_payload_len, materialize_overflow, overflow_page_capacity,
    overflow_pages_needed, parse_cell, read_cell_payload, split_cell_payload, validate_overflow,
    Error, OverflowPageReader, OverflowPageWriter, PageConfig, PageKind, PageNo, PageSliceStore,
    ParsedCell, VecPageStore, OVERFLOW_HEADER_SIZE,
};

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, hex encoding, deterministic xorshift64 PRNG
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-overflow-{prefix}-{pid}-{id}"));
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

fn page_slice(db_bytes: &[u8], page_size: u32, page_no: u32) -> &[u8] {
    let ps = page_size as usize;
    let start = (page_no as usize - 1) * ps;
    &db_bytes[start..start + ps]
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

fn from_hex(s: &str) -> Vec<u8> {
    let bytes = s.trim().as_bytes();
    assert!(bytes.len().is_multiple_of(2), "hex string must have even length");
    let nibble = |c: u8| match c {
        b'0'..=b'9' => c - b'0',
        b'A'..=b'F' => c - b'A' + 10,
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("invalid hex char: {c}"),
    };
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.as_chunks::<2>().0 {
        out.push((nibble(chunk[0]) << 4) | nibble(chunk[1]));
    }
    out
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

    fn next_u8(&mut self) -> u8 {
        self.next_u64() as u8
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for b in buf.iter_mut() {
            *b = self.next_u8();
        }
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        let mut i = slice.len();
        while i > 1 {
            let j = self.next_usize(i);
            i -= 1;
            slice.swap(i, j);
        }
    }
}

fn varint_len(mut v: u64) -> usize {
    let mut n = 1usize;
    while v >= 0x80 && n < 9 {
        v >>= 7;
        n += 1;
    }
    n
}

/// Computes the exact BLOB length `n` for a table `(id INTEGER PRIMARY KEY, data BLOB)`
/// row so that the SQLite record payload length equals `target_payload`.
fn blob_len_for_table_payload(target_payload: usize) -> usize {
    for n in 0..=target_payload {
        let st = 12u64 + 2 * (n as u64);
        let body_hdr = 1 + varint_len(st); // serial_type(NULL=0) + serial_type(BLOB)
        let hdr_len = body_hdr + varint_len(body_hdr as u64 + 1);
        let hdr_len = if varint_len(hdr_len as u64) + body_hdr == hdr_len {
            hdr_len
        } else {
            body_hdr + varint_len(hdr_len as u64)
        };
        if hdr_len + n == target_payload {
            return n;
        }
    }
    panic!("could not find blob length for target table payload {target_payload}");
}

/// Computes the exact BLOB length `n` for an index `(k BLOB, rowid)` entry with
/// `rowid` in `2..=127` (1-byte signed int serial type 1, 1-byte body) so that
/// the SQLite index record payload length equals `target_payload`.
fn blob_len_for_index_payload(target_payload: usize) -> usize {
    for n in 0..=target_payload {
        let st = 12u64 + 2 * (n as u64);
        let body_hdr = varint_len(st) + 1; // serial_type(BLOB) + serial_type(int8=1)
        let hdr_len = body_hdr + varint_len(body_hdr as u64 + 1);
        let hdr_len = if varint_len(hdr_len as u64) + body_hdr == hdr_len {
            hdr_len
        } else {
            body_hdr + varint_len(hdr_len as u64)
        };
        if hdr_len + n + 1 == target_payload {
            return n;
        }
    }
    panic!("could not find blob length for target index payload {target_payload}");
}

fn deterministic_blob(tag: u64, len: usize) -> Vec<u8> {
    let mut rng = Rng::new(0x51A7_E0F1_0000_0001 ^ tag.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let mut out = vec![0u8; len];
    rng.fill_bytes(&mut out);
    // Stamp row tag in first 4 bytes when large enough for easy debugging.
    if len >= 4 {
        let tb = (tag as u32).to_be_bytes();
        out[..4].copy_from_slice(&tb);
    }
    out
}

fn page_no(n: u32) -> PageNo {
    PageNo::new(n).expect("non-zero PageNo")
}

/// Minimal custom `OverflowPageReader` to test arbitrary invalid `usable_size`
/// values or short page buffers that `VecPageStore` prevents at construction.
struct RawMockStore {
    usable_size: usize,
    page_count: u32,
    pages: BTreeMap<u32, Vec<u8>>,
}

impl OverflowPageReader for RawMockStore {
    fn page_count(&self) -> u32 {
        self.page_count
    }

    fn usable_size(&self) -> usize {
        self.usable_size
    }

    fn read_page(&self, page_no: u32) -> Option<&[u8]> {
        self.pages.get(&page_no).map(Vec::as_slice)
    }
}

struct InvalidUsableWriter {
    usable_size: usize,
    page_count: u32,
}

impl OverflowPageWriter for InvalidUsableWriter {
    fn page_count(&self) -> u32 {
        self.page_count
    }

    fn usable_size(&self) -> usize {
        self.usable_size
    }

    fn write_page(&mut self, _page_no: u32, _data: &[u8]) -> Result<(), Error> {
        Ok(())
    }
}

// ===========================================================================
// Suite 1: Real C sqlite3 (3.51.0) overflow fixtures (table + index)
// ===========================================================================

#[test]
fn interop_sqlite3_table_overflow_boundaries_multiple_page_sizes() {
    for &page_size in &[512u32, 1024, 4096] {
        let dir = TempDir::new(&format!("tbl-ps{page_size}"));
        let db_path = dir.path.join("tbl_overflow.db");

        // Initialize DB first so we read sqlite3's actual reserved_space (e.g. 12 bytes
        // on builds with checksum/extension reserved space) and compute exact usable_size.
        run_sqlite3(
            &db_path,
            &format!(
                "PRAGMA page_size = {page_size};\n\
                 PRAGMA auto_vacuum = NONE;\n\
                 CREATE TABLE t (id INTEGER PRIMARY KEY, data BLOB NOT NULL);\n"
            ),
        );
        let init_bytes = fs::read(&db_path).expect("read initial sqlite3 db");
        let init_hdr = decode_header(&init_bytes[..100]).expect("decode initial header");
        assert_eq!(init_hdr.page_size, page_size);
        let usable = (init_hdr.page_size - init_hdr.reserved_space as u32) as usize;
        let max_local = usable - 35;
        let ov_cap = overflow_page_capacity(usable).unwrap();

        let target_payloads = [
            max_local - 1,
            max_local,
            max_local + 1,
            max_local + ov_cap,          // 2 overflow pages
            max_local + ov_cap * 2 + 17, // 3 overflow pages
            max_local + ov_cap * 5 + 3,  // 6 overflow pages
        ];

        let mut expected_blobs: BTreeMap<i64, (usize, Vec<u8>)> = BTreeMap::new();
        let mut sql = String::new();
        for (idx, &target_len) in target_payloads.iter().enumerate() {
            let id = (idx + 1) as i64;
            let blob_len = blob_len_for_table_payload(target_len);
            let blob = deterministic_blob(id as u64 + (page_size as u64) * 100, blob_len);
            sql.push_str(&format!(
                "INSERT INTO t (id, data) VALUES ({id}, X'{}');\n",
                to_hex_upper(&blob)
            ));
            expected_blobs.insert(id, (target_len, blob));
        }
        run_sqlite3(&db_path, &sql);

        // Confirm sqlite3 itself reads back the exact blobs.
        let readback = run_sqlite3(&db_path, "SELECT id, hex(data) FROM t ORDER BY id;\n");
        let mut readback_count = 0usize;
        for line in readback.lines() {
            let (id_str, hex_str) = line.split_once('|').expect("id|hex row");
            let id: i64 = id_str.parse().unwrap();
            let got = from_hex(hex_str);
            assert_eq!(got, expected_blobs[&id].1, "sqlite3 readback mismatch for id={id}");
            readback_count += 1;
        }
        assert_eq!(readback_count, expected_blobs.len());

        // Now decode raw .db bytes with vsqlite-core.
        let db_bytes = fs::read(&db_path).expect("read sqlite3 db");
        let hdr = decode_header(&db_bytes[..100]).expect("decode db header");
        assert_eq!(hdr.page_size, page_size);
        let hdr_usable = (hdr.page_size - hdr.reserved_space as u32) as usize;
        assert_eq!(hdr_usable, usable);

        let store = PageSliceStore::new(&db_bytes, hdr.page_size as usize, hdr_usable)
            .expect("create PageSliceStore");
        let page_count = OverflowPageReader::page_count(&store);

        let mut found_rows: BTreeMap<i64, (u64, bool, Vec<u8>)> = BTreeMap::new();
        for pno in 1..=page_count {
            let raw = page_slice(&db_bytes, hdr.page_size, pno);
            // Skip non-B-tree pages (overflow pages have arbitrary next_page headers).
            let btree_off = if pno == 1 { 100 } else { 0 };
            let kind = match PageKind::from_byte(raw[btree_off]) {
                Ok(k) => k,
                Err(_) => continue,
            };
            let cfg = PageConfig::new(hdr.page_size, hdr.reserved_space, pno == 1).unwrap();
            let page = match decode_page(cfg, raw) {
                Ok(p) => p,
                Err(_) => continue,
            };
            if page.kind != PageKind::LeafTable || pno == 1 {
                continue;
            }
            let _ = kind;
            for cell in page.parsed_cells().expect("parse table leaf cells") {
                if let ParsedCell::LeafTable {
                    rowid,
                    total_payload_len,
                    overflow_page,
                    ..
                } = cell
                {
                    let materialized = read_cell_payload(&store, &cell)
                        .unwrap_or_else(|e| panic!("read_cell_payload failed for ps={page_size} rowid={rowid}: {e:?}"));
                    assert_eq!(materialized.len() as u64, total_payload_len);
                    found_rows.insert(
                        rowid,
                        (total_payload_len, overflow_page.is_some(), materialized),
                    );
                }
            }
        }

        assert_eq!(
            found_rows.len(),
            expected_blobs.len(),
            "ps={page_size}: did not recover all inserted table rows"
        );
        for (id, (target_len, blob)) in &expected_blobs {
            let (total_len, has_ov, payload) = &found_rows[id];
            assert_eq!(
                *total_len as usize, *target_len,
                "ps={page_size} id={id}: total_payload_len mismatch"
            );
            assert_eq!(
                *has_ov,
                *target_len > max_local,
                "ps={page_size} id={id}: overflow flag mismatch"
            );
            assert!(
                payload.ends_with(blob),
                "ps={page_size} id={id}: materialized payload does not end with expected BLOB"
            );
            // Also verify the exact inline+overflow split matches SQLite's threshold.
            let (expected_inline, expected_ov) =
                inline_payload_len(PageKind::LeafTable, usable, *total_len).unwrap();
            assert_eq!(expected_ov, *has_ov);
            let (_, ov_slice) =
                split_cell_payload(PageKind::LeafTable, usable, payload).unwrap();
            assert_eq!(payload.len() - ov_slice.len(), expected_inline);
        }
    }
}

#[test]
fn interop_sqlite3_index_leaf_and_interior_overflow() {
    for &page_size in &[512u32, 1024] {
        let dir = TempDir::new(&format!("idx-ps{page_size}"));
        let db_path = dir.path.join("idx_overflow.db");

        // Initialize DB first to read sqlite3's actual reserved_space and usable_size.
        run_sqlite3(
            &db_path,
            &format!(
                "PRAGMA page_size = {page_size};\n\
                 PRAGMA auto_vacuum = NONE;\n\
                 CREATE TABLE t (id INTEGER PRIMARY KEY, k BLOB NOT NULL);\n\
                 CREATE INDEX idx_k ON t (k);\n"
            ),
        );
        let init_bytes = fs::read(&db_path).expect("read initial sqlite3 index db");
        let init_hdr = decode_header(&init_bytes[..100]).expect("decode initial header");
        assert_eq!(init_hdr.page_size, page_size);
        let usable = (init_hdr.page_size - init_hdr.reserved_space as u32) as usize;
        let max_local = ((usable - 12) * 64 / 255) - 23;
        let ov_cap = overflow_page_capacity(usable).unwrap();

        let mut expected_keys: BTreeMap<Vec<u8>, (i64, usize)> = BTreeMap::new();
        let mut sql = String::new();

        // Insert boundary rows first (ids 2..=6 so rowid serial type is always 1 = 1-byte int).
        let boundary_payloads = [
            max_local - 1,
            max_local,
            max_local + 1,
            max_local + ov_cap + 13,     // 2 overflow pages
            max_local + ov_cap * 2 + 29, // 3 overflow pages
        ];
        for (i, &target_len) in boundary_payloads.iter().enumerate() {
            let id = (i + 2) as i64;
            let blob_len = blob_len_for_index_payload(target_len);
            let blob = deterministic_blob(0x1000 + id as u64, blob_len);
            sql.push_str(&format!(
                "INSERT INTO t (id, k) VALUES ({id}, X'{}');\n",
                to_hex_upper(&blob)
            ));
            expected_keys.insert(blob, (id, target_len));
        }

        // Insert additional rows with keys > max_local so the index B-tree splits and promotes
        // overflowing separator keys into InteriorIndex (0x02) pages.
        for id in 7..=50i64 {
            let target_len = max_local + 1 + ((id as usize * 37) % (ov_cap + 64));
            let blob_len = blob_len_for_index_payload(target_len);
            let blob = deterministic_blob(0x2000 + id as u64, blob_len);
            sql.push_str(&format!(
                "INSERT INTO t (id, k) VALUES ({id}, X'{}');\n",
                to_hex_upper(&blob)
            ));
            expected_keys.insert(blob, (id, target_len));
        }
        run_sqlite3(&db_path, &sql);

        let db_bytes = fs::read(&db_path).expect("read sqlite3 index db");
        let hdr = decode_header(&db_bytes[..100]).expect("decode header");
        assert_eq!(hdr.page_size, page_size);
        let hdr_usable = (hdr.page_size - hdr.reserved_space as u32) as usize;
        let store = PageSliceStore::new(&db_bytes, hdr.page_size as usize, hdr_usable)
            .expect("create PageSliceStore");

        // Query dbstat to get exact index B-tree page numbers (avoids mistaking overflow pages for B-tree headers).
        let idx_pages_out = run_sqlite3(
            &db_path,
            "SELECT DISTINCT pageno FROM dbstat WHERE name = 'idx_k' AND pagetype IN ('leaf', 'internal') ORDER BY pageno;\n",
        );

        let mut seen_leaf_index_ov = false;
        let mut seen_interior_index_ov = false;
        let mut found_boundary_lengths: Vec<usize> = Vec::new();
        let mut verified_index_cells = 0usize;

        for line in idx_pages_out.lines() {
            let pno: u32 = line.trim().parse().expect("parse pageno");
            let cfg = PageConfig::new(hdr.page_size, hdr.reserved_space, pno == 1).unwrap();
            let raw = page_slice(&db_bytes, hdr.page_size, pno);
            let page = decode_page(cfg, raw)
                .unwrap_or_else(|e| panic!("decode index page {pno} failed: {e:?}"));
            assert!(page.kind.is_index());

            for cell in page.parsed_cells().expect("parse index cells") {
                let (total_len, has_ov) = match cell {
                    ParsedCell::LeafIndex {
                        total_payload_len,
                        overflow_page,
                        ..
                    } => {
                        if overflow_page.is_some() {
                            seen_leaf_index_ov = true;
                        }
                        (total_payload_len, overflow_page.is_some())
                    }
                    ParsedCell::InteriorIndex {
                        total_payload_len,
                        overflow_page,
                        ..
                    } => {
                        if overflow_page.is_some() {
                            seen_interior_index_ov = true;
                        }
                        (total_payload_len, overflow_page.is_some())
                    }
                    _ => panic!("unexpected non-index cell on index page {pno}"),
                };

                let payload = read_cell_payload(&store, &cell).unwrap_or_else(|e| {
                    panic!(
                        "read_cell_payload failed on ps={page_size} page={pno} kind={:?}: {e:?}",
                        page.kind
                    )
                });
                assert_eq!(payload.len() as u64, total_len);
                assert_eq!(has_ov, (total_len as usize) > max_local);

                // Every index record ends with `[k_bytes][rowid_u8]`, where `rowid` is in 2..=50.
                let rowid_byte = *payload.last().expect("non-empty index payload");
                let found_match = expected_keys.iter().find(|(k, (id, target_len))| {
                    *id == rowid_byte as i64
                        && *target_len == payload.len()
                        && payload.len() > k.len() + 1
                        && &payload[payload.len() - 1 - k.len()..payload.len() - 1] == k.as_slice()
                });
                assert!(
                    found_match.is_some(),
                    "ps={page_size} page={pno} kind={:?}: index cell payload (len={}) did not match any inserted key",
                    page.kind,
                    payload.len()
                );
                found_boundary_lengths.push(payload.len());
                verified_index_cells += 1;
            }
        }

        assert!(
            verified_index_cells >= expected_keys.len(),
            "ps={page_size}: expected at least {} index cells, got {verified_index_cells}",
            expected_keys.len()
        );
        assert!(
            seen_leaf_index_ov,
            "ps={page_size}: expected at least one overflowing LeafIndex cell"
        );
        assert!(
            seen_interior_index_ov,
            "ps={page_size}: expected at least one overflowing InteriorIndex cell"
        );
        for &target in &boundary_payloads {
            assert!(
                found_boundary_lengths.contains(&target),
                "ps={page_size}: missing index cell with exact boundary payload length {target}"
            );
        }
    }
}

// ===========================================================================
// Suite 2: Adversarial corrupt overflow graphs
// ===========================================================================

#[test]
fn corrupt_self_loop_and_cycles_and_lasso() {
    let usable = 512;
    let cap = overflow_page_capacity(usable).unwrap();
    let fuel = default_overflow_fuel(10);

    // Self-loop: 2 -> 2
    let mut store = VecPageStore::new(10, usable).unwrap();
    store.page_mut(2).unwrap()[..4].copy_from_slice(&2u32.to_be_bytes());
    assert_eq!(validate_overflow(&store, 2, cap, fuel), Err(Error::Corrupt));

    // 2-cycle: 2 -> 3 -> 2
    let mut store = VecPageStore::new(10, usable).unwrap();
    store.page_mut(2).unwrap()[..4].copy_from_slice(&3u32.to_be_bytes());
    store.page_mut(3).unwrap()[..4].copy_from_slice(&2u32.to_be_bytes());
    assert_eq!(
        validate_overflow(&store, 2, cap * 2, fuel),
        Err(Error::Corrupt)
    );

    // 5-cycle: 2 -> 3 -> 4 -> 5 -> 6 -> 2
    let mut store = VecPageStore::new(10, usable).unwrap();
    for (from, to) in [(2u32, 3u32), (3, 4), (4, 5), (5, 6), (6, 2)] {
        store.page_mut(from).unwrap()[..4].copy_from_slice(&to.to_be_bytes());
    }
    assert_eq!(
        validate_overflow(&store, 2, cap * 5, fuel),
        Err(Error::Corrupt)
    );

    // Lasso / repeated page: 2 -> 3 -> 4 -> 3
    let mut store = VecPageStore::new(10, usable).unwrap();
    store.page_mut(2).unwrap()[..4].copy_from_slice(&3u32.to_be_bytes());
    store.page_mut(3).unwrap()[..4].copy_from_slice(&4u32.to_be_bytes());
    store.page_mut(4).unwrap()[..4].copy_from_slice(&3u32.to_be_bytes());
    assert_eq!(
        validate_overflow(&store, 2, cap * 3, fuel),
        Err(Error::Corrupt)
    );
    assert_eq!(
        validate_overflow(&store, 2, cap * 10, fuel),
        Err(Error::Corrupt)
    );
}

#[test]
fn corrupt_zero_and_oob_page_ids() {
    let usable = 512;
    let store = VecPageStore::new(5, usable).unwrap();
    let fuel = default_overflow_fuel(OverflowPageReader::page_count(&store));

    // Page 0 when overflow_len > 0
    assert_eq!(validate_overflow(&store, 0, 1, fuel), Err(Error::Corrupt));
    assert_eq!(validate_overflow(&store, 0, 508, fuel), Err(Error::Corrupt));

    // Non-zero first_page when overflow_len == 0
    assert_eq!(validate_overflow(&store, 2, 0, fuel), Err(Error::Corrupt));
    assert_eq!(validate_overflow(&store, 99, 0, fuel), Err(Error::Corrupt));

    // Valid empty chain
    let empty = validate_overflow(&store, 0, 0, fuel).unwrap();
    assert!(empty.pages.is_empty());
    assert_eq!(empty.overflow_len, 0);

    // Out-of-bounds first_page
    assert_eq!(validate_overflow(&store, 6, 10, fuel), Err(Error::Corrupt));
    assert_eq!(
        validate_overflow(&store, u32::MAX, 10, fuel),
        Err(Error::Corrupt)
    );

    // In-bounds first_page whose next_page pointer is OOB
    let mut store2 = VecPageStore::new(5, usable).unwrap();
    store2.page_mut(2).unwrap()[..4].copy_from_slice(&6u32.to_be_bytes());
    assert_eq!(
        validate_overflow(&store2, 2, 600, fuel),
        Err(Error::Corrupt)
    );
    store2.page_mut(2).unwrap()[..4].copy_from_slice(&u32::MAX.to_be_bytes());
    assert_eq!(
        validate_overflow(&store2, 2, 600, fuel),
        Err(Error::Corrupt)
    );
}

#[test]
fn corrupt_truncated_pages_length_mismatch_and_fuel() {
    let usable = 512;
    let cap = overflow_page_capacity(usable).unwrap();

    // Truncated page buffers (< 4 bytes and < usable_size)
    let mut pages = BTreeMap::new();
    pages.insert(2, vec![0u8; 2]);
    let short_store = RawMockStore {
        usable_size: usable,
        page_count: 4,
        pages,
    };
    assert_eq!(
        validate_overflow(&short_store, 2, 10, default_overflow_fuel(4)),
        Err(Error::Corrupt)
    );

    let mut pages = BTreeMap::new();
    pages.insert(2, vec![0u8; usable - 1]);
    let almost_store = RawMockStore {
        usable_size: usable,
        page_count: 4,
        pages,
    };
    assert_eq!(
        validate_overflow(&almost_store, 2, 10, default_overflow_fuel(4)),
        Err(Error::Corrupt)
    );

    // Invalid usable_size in reader
    let bad_usable = RawMockStore {
        usable_size: 479,
        page_count: 4,
        pages: BTreeMap::new(),
    };
    assert_eq!(
        validate_overflow(&bad_usable, 0, 0, default_overflow_fuel(4)),
        Err(Error::Corrupt)
    );

    // Valid 3-page chain: 2 -> 3 -> 4 -> 0
    let mut store = VecPageStore::new(6, usable).unwrap();
    let free: Vec<PageNo> = [2, 3, 4].into_iter().map(page_no).collect();
    let payload = vec![0xAB; cap * 3];
    let first = build_overflow(&mut store, &payload, &free).unwrap().unwrap();
    assert_eq!(first.get(), 2);
    let fuel = default_overflow_fuel(6);

    // Insufficient capacity (chain ends after 3 pages, but overflow_len needs 4)
    assert_eq!(
        validate_overflow(&store, 2, cap * 3 + 1, fuel),
        Err(Error::Corrupt)
    );

    // Extra trailing overflow page (chain has 3 pages, but overflow_len only needs 2)
    assert_eq!(
        validate_overflow(&store, 2, cap * 2, fuel),
        Err(Error::Corrupt)
    );
    assert_eq!(
        validate_overflow(&store, 2, cap * 2 - 1, fuel),
        Err(Error::Corrupt)
    );

    // Exhausted fuel (chain length 3 needs at least fuel=3)
    assert_eq!(validate_overflow(&store, 2, cap * 3, 0), Err(Error::Corrupt));
    assert_eq!(validate_overflow(&store, 2, cap * 3, 1), Err(Error::Corrupt));
    assert_eq!(validate_overflow(&store, 2, cap * 3, 2), Err(Error::Corrupt));
    assert!(validate_overflow(&store, 2, cap * 3, 3).is_ok());

    // InteriorTable cell passed to read_cell_payload
    let interior_cell = ParsedCell::InteriorTable {
        left_child: 2,
        rowid: 10,
        byte_len: 5,
    };
    assert_eq!(
        read_cell_payload(&store, &interior_cell),
        Err(Error::Corrupt)
    );

    // materialize_overflow with mismatched total_payload_len
    let chain = validate_overflow(&store, 2, payload.len(), fuel).unwrap();
    assert_eq!(
        materialize_overflow(&store, &[1, 2, 3], &chain, payload.len() + 2),
        Err(Error::Corrupt)
    );

    // PageSliceStore::new invalid args
    let buf = vec![0u8; 1024];
    assert_eq!(PageSliceStore::new(&buf, 479, 479).unwrap_err(), Error::Corrupt);
    assert_eq!(PageSliceStore::new(&buf, 512, 479).unwrap_err(), Error::Corrupt);
    assert_eq!(PageSliceStore::new(&buf, 512, 513).unwrap_err(), Error::Corrupt);
    assert_eq!(PageSliceStore::new(&buf, 65_537, 512).unwrap_err(), Error::Corrupt);
}

#[test]
fn build_overflow_negative_cases() {
    let usable = 512;
    let cap = overflow_page_capacity(usable).unwrap();
    let mut store = VecPageStore::new(5, usable).unwrap();

    // Duplicate free_pages within the needed prefix
    let payload_2 = vec![1u8; cap + 10];
    let dup = vec![page_no(2), page_no(2)];
    assert_eq!(
        build_overflow(&mut store, &payload_2, &dup),
        Err(Error::Corrupt)
    );

    // OOB free_page
    let oob = vec![page_no(2), page_no(6)];
    assert_eq!(
        build_overflow(&mut store, &payload_2, &oob),
        Err(Error::Corrupt)
    );

    // Insufficient free_pages
    let short = vec![page_no(2)];
    assert_eq!(
        build_overflow(&mut store, &payload_2, &short),
        Err(Error::Corrupt)
    );

    // Invalid usable_size
    let mut bad_low = InvalidUsableWriter {
        usable_size: 479,
        page_count: 10,
    };
    assert_eq!(
        build_overflow(&mut bad_low, &payload_2, &[page_no(2), page_no(3)]),
        Err(Error::Corrupt)
    );
    let mut bad_high = InvalidUsableWriter {
        usable_size: 65_537,
        page_count: 10,
    };
    assert_eq!(
        build_overflow(&mut bad_high, &payload_2, &[page_no(2), page_no(3)]),
        Err(Error::Corrupt)
    );
}

// ===========================================================================
// Suite 3: Deterministic PRNG property tests
// ===========================================================================

#[test]
fn prng_roundtrip_property_across_usable_sizes_and_boundaries() {
    let usable_sizes = [480usize, 512, 1024, 4096, 8192];
    let mut rng = Rng::new(0xDEAD_BEEF_CAFE_BABE);

    for &usable in &usable_sizes {
        let cap = overflow_page_capacity(usable).unwrap();
        let max_tbl_local = usable - 35;
        let max_idx_local = ((usable - 12) * 64 / 255) - 23;

        // Deterministic boundary lengths + random lengths up to ~10 overflow pages.
        let mut payload_lens = vec![
            0usize,
            1,
            max_idx_local - 1,
            max_idx_local,
            max_idx_local + 1,
            max_tbl_local - 1,
            max_tbl_local,
            max_tbl_local + 1,
            max_tbl_local + cap - 1,
            max_tbl_local + cap,
            max_tbl_local + cap + 1,
            max_tbl_local + cap * 3,
            max_tbl_local + cap * 10,
            cap - 1,
            cap,
            cap + 1,
        ];
        for _ in 0..24 {
            payload_lens.push(rng.next_usize(cap * 10 + 128));
        }

        let max_needed = payload_lens
            .iter()
            .map(|&l| overflow_pages_needed(usable, l as u64).unwrap() as usize)
            .max()
            .unwrap();
        let store_pages = max_needed + 4; // extra room including unused page 1

        for &len in &payload_lens {
            let mut full_payload = vec![0u8; len];
            rng.fill_bytes(&mut full_payload);

            // Shuffle disjoint free pages in 2..=store_pages.
            let mut free_pages: Vec<PageNo> =
                (2..=store_pages as u32).map(page_no).collect();
            rng.shuffle(&mut free_pages);

            for &kind in &[PageKind::LeafTable, PageKind::LeafIndex] {
                let mut store = VecPageStore::new(store_pages, usable).unwrap();
                let (inline, overflow) = split_cell_payload(kind, usable, &full_payload).unwrap();
                let expected_pages = overflow_pages_needed(usable, overflow.len() as u64).unwrap();

                let first = build_overflow(&mut store, overflow, &free_pages).unwrap();
                assert_eq!(first.is_some(), !overflow.is_empty());

                let cell_bytes = match kind {
                    PageKind::LeafTable => {
                        let rowid = (rng.next_u64() & 0x00FF_FFFF_FFFF) as i64;
                        encode_leaf_table_cell(
                            usable,
                            full_payload.len() as u64,
                            rowid,
                            inline,
                            first.map(PageNo::get),
                        )
                        .unwrap()
                    }
                    PageKind::LeafIndex => encode_leaf_index_cell(
                        usable,
                        full_payload.len() as u64,
                        inline,
                        first.map(PageNo::get),
                    )
                    .unwrap(),
                    _ => unreachable!(),
                };

                let parsed = parse_cell(kind, usable, &cell_bytes).unwrap();
                assert_eq!(parsed.byte_len(), cell_bytes.len());

                let fuel = default_overflow_fuel(OverflowPageReader::page_count(&store));
                let chain =
                    validate_overflow(&store, first.map_or(0, PageNo::get), overflow.len(), fuel)
                        .unwrap();
                assert_eq!(chain.pages.len() as u64, expected_pages);
                assert_eq!(chain.overflow_len, overflow.len());

                // Verify the exact chain page ordering matches the shuffled prefix of free_pages.
                for (i, &pno) in chain.pages.iter().enumerate() {
                    assert_eq!(pno, free_pages[i]);
                }

                // Verify tail zero-padding on final overflow page.
                if let Some(&last_pno) = chain.pages.last() {
                    let rem = overflow.len() % cap;
                    if rem != 0 {
                        let last_page = store.read_page(last_pno.get()).unwrap();
                        let tail = &last_page[OVERFLOW_HEADER_SIZE + rem..];
                        assert!(
                            tail.iter().all(|&b| b == 0),
                            "final overflow page tail bytes must be zero-padded"
                        );
                    }
                }

                let via_materialize =
                    materialize_overflow(&store, inline, &chain, full_payload.len()).unwrap();
                assert_eq!(via_materialize, full_payload);

                let via_cell = read_cell_payload(&store, &parsed).unwrap();
                assert_eq!(via_cell, full_payload);
            }
        }
    }
}
