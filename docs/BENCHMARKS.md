# Benchmarks & Performance Guardrails

`crates/vsqlite-bench` hosts the Criterion microbenchmark suite for `vsqlite-core` and `vsqlite-vfs`. Keeping benchmarks in a dedicated workspace crate ensures `vsqlite-core` remains `#![no_std]` and dependency-free.

## Running the Benchmarks

```bash
# Quick baseline check (used in local dev / PR receipts)
cargo bench -p vsqlite-bench -- --quick

# Full statistical run
cargo bench -p vsqlite-bench

# Individual suites
cargo bench -p vsqlite-bench --bench codec_benches
cargo bench -p vsqlite-bench --bench pager_wal_benches
cargo bench -p vsqlite-bench --bench btree_benches
cargo bench -p vsqlite-bench --bench sql_benches
```

`cargo test --workspace` compiles cleanly without executing Criterion benchmarks.

## Performance Targets vs. C `sqlite3`

All verified safe-Rust hot paths (`#![forbid(unsafe_code)]`, panic-free decoding, Aeneas-compatible loops) are tracked against upstream C `sqlite3`:

| Phase | Workload | Guardrail (vs. C `sqlite3`) | Stretch Goal |
| :--- | :--- | :--- | :--- |
| **Phase 0 — Codecs** | Varint encode/decode, 100-byte DB header codec, WAL 4 KiB cumulative checksum | **≤ 1.5×** | **≤ 1.2×** |
| **Phase 1 — Pager & WAL** | Warm page cache hit, WAL commit (1 / 16 pages), WAL crash recovery scan (64 frames) | **≤ 1.5×** | **≤ 1.2×** |
| **Phase 2 — B-Tree** | Point lookups, sequential range scans, bulk inserts (WAL mode) | **≤ 1.5×** | **≤ 1.2×** |

## Baseline Results (Phase 0.4 + Phase 1)

Captured with `cargo bench -p vsqlite-bench -- --quick`:

- **Commit base:** `4d8b296` (`main`)
- **Hardware / OS:** Apple M4 Pro, Darwin 25.6.0 (`arm64`)
- **Rust toolchain:** `rustc 1.100.1 (20ddd0171 2026-11-25)`
- **Host C SQLite:** `3.51.0` (reference version for future head-to-head harnesses)
- **Criterion config:** `0.5` (`default-features = false`, `cargo_bench_support`)

### Codecs (`codec_benches`)

| Benchmark | Median Time (ns/op) | Throughput | Notes |
| :--- | ---: | ---: | :--- |
| `varint_encode/1_byte` | `0.819 ns` (`818.68 ps`) | — | `0x7f` |
| `varint_encode/2_byte` | `1.005 ns` | — | `0x3fff` |
| `varint_encode/4_byte` | `1.497 ns` | — | `0x0fff_ffff` |
| `varint_encode/9_byte` | `2.722 ns` | — | `u64::MAX` |
| `varint_decode/1_byte` | `0.770 ns` (`770.23 ps`) | — | `0x7f` |
| `varint_decode/2_byte` | `1.249 ns` | — | `0x3fff` |
| `varint_decode/4_byte` | `1.739 ns` | — | `0x0fff_ffff` |
| `varint_decode/9_byte` | `2.989 ns` | — | `u64::MAX` |
| `header_decode` | `6.366 ns` | — | 100-byte SQLite3 DB header + validation |
| `header_encode` | `4.914 ns` | — | 100-byte SQLite3 DB header + validation |
| `wal_checksum_4kib/le` | `1,152.2 ns` (`1.1522 µs`) | `3,390 MiB/s` (`3.3108 GiB/s`) | 4 KiB page, little-endian magic |
| `wal_checksum_4kib/be` | `1,154.3 ns` (`1.1543 µs`) | `3,384 MiB/s` (`3.3049 GiB/s`) | 4 KiB page, big-endian magic |
| `record_encode` | `50.894 ns` | — | 6-column record (`NULL`, `i8`, `i48`, `f64`, 25B `TEXT`, 8B `BLOB`) |
| `record_decode` | `95.059 ns` | — | 6-column record (`NULL`, `i8`, `i48`, `f64`, 25B `TEXT`, 8B `BLOB`) |

### Phase 1 Storage (`pager_wal_benches`)

| Benchmark | Median Time (ns/op) | Throughput | Notes |
| :--- | ---: | ---: | :--- |
| `pager_cache_hit_4kib/warm_read` | `2.683 ns` | `1,455,718 MiB/s` (`1421.6 GiB/s`)* | Arena cache hit (`read_page` + `page_bytes[0]` + `unpin`) |
| `wal_commit_1_page_sim/commit` | `1,460.7 ns` (`1.4607 µs`) | `2,674 MiB/s` (`2.6116 GiB/s`) | In-memory `SimDisk` write + cumulative checksum + `sync()` |
| `wal_commit_16_pages_sim/commit` | `25,528 ns` (`25.528 µs`) | `2,448 MiB/s` (`2.3909 GiB/s`) | 16 × 4 KiB pages on `SimDisk`, chained checksum + `sync()` |
| `wal_recover_64_frames/scan` | `75,790 ns` (`75.790 µs`) | `3,318 MiB/s` (`3.2405 GiB/s`) | `recover_wal` over 64 committed 4 KiB frames (`263,712` bytes) |

*\*Logical zero-copy read rate for a 4 KiB page reference from the warm arena cache (no page copy performed).*

### Phase 2 B-Tree Read Operations (`btree_benches`)

Captured on the Phase 2.4 B-tree cursor branch with `cargo bench -p vsqlite-bench --bench btree_benches -- --quick` over a deterministic 4 KiB page-size fixture (1,000 rows, multi-level height-1 Table B+Tree and height-1 Index B-Tree validated with `validate_tree_binary`):

| Benchmark | Median Time (ns/op) | Throughput | Notes |
| :--- | ---: | ---: | :--- |
| `btree_table_point_lookup/slice_store` | `2,246.1 ns` (`2.2461 µs`) | — | `lookup_table` on 1,000-row Table B+Tree (`rowid = 543`, 13 leaves + root) |
| `btree_table_point_lookup/pager_warm` | `2,303.1 ns` (`2.3031 µs`) | — | `lookup_table` via warm `PagerPageStore` over `SimDisk` (+2.5% vs. `slice_store`) |
| `btree_index_point_lookup/slice_store` | `2,910.1 ns` (`2.9101 µs`) | — | `lookup_index_binary` on 1,000-entry Index B-Tree (text + rowid key, 11 leaves + root) |
| `btree_table_range_scan_64/slice_store` | `7,035.5 ns` (`7.0355 µs`) | — | `scan_table` returning 64 consecutive rows (`400..=463`, ~110 ns/row) |
| `btree_index_range_scan_64/slice_store` | `9,889.4 ns` (`9.8894 µs`) | — | `scan_index_binary` returning 64 consecutive index entries (~155 ns/entry) |

### Phase 2.5 B-Tree Bulk Insert Operations (`btree_benches`)

Captured on `feat/issue-17-btree-insert` with `cargo bench -p vsqlite-bench --bench btree_benches -- bulk_insert --warm-up-time 1 --measurement-time 2` inserting 500 entries into an empty 4 KiB `VecPageStore` (including leaf/interior/root splits):

| Benchmark | Median Time (ms/500 ops) | Per-Entry | Notes |
| :--- | ---: | ---: | :--- |
| `btree_table_bulk_insert_seq_500` | `2.5515 ms` | `~5.10 µs/row` | `insert_table`, sequential rowids `1..=500` (`[2.5398, 2.5636] ms`) |
| `btree_table_bulk_insert_rand_500` | `2.8301 ms` | `~5.66 µs/row` | `insert_table`, deterministic shuffled rowids `1..=500` (`[2.8057, 2.8567] ms`) |
| `btree_index_bulk_insert_seq_500` | `3.0645 ms` | `~6.13 µs/entry` | `insert_index_binary`, sequential text+rowid keys (`[3.0559, 3.0730] ms`) |
| `btree_index_bulk_insert_rand_500` | `3.9790 ms` | `~7.96 µs/entry` | `insert_index_binary`, deterministic shuffled keys (`[3.7806, 4.2217] ms`) |

### Phase 2.6 B-Tree Delete & Rebalance Operations (`btree_benches`)

Captured on `feat/issue-18-btree-delete` (`643913e`) with `cargo bench -p vsqlite-bench --bench btree_benches -- --quick` over 4 KiB `VecPageStore` fixtures pre-populated with 500 entries (multi-level height-1 trees validated with `validate_tree_binary`, cloned outside the timed region via `iter_batched`):

| Benchmark | Median Time (ms) | Per-Op | Notes |
| :--- | ---: | ---: | :--- |
| `btree_table_bulk_delete_seq_500` | `1.8978 ms` | `~3.80 µs/row` | `delete_table`, sequential delete of all 500 rows triggering merges + root shrinkage (`[1.8974, 1.8979] ms`) |
| `btree_table_mixed_insert_delete_500` | `2.6967 ms` | `~5.39 µs/mut` | 250 deletes + 250 inserts + 250 lookups interleaved on 500-row Table B+Tree (`[2.6942, 2.7065] ms`) |
| `btree_index_bulk_delete_seq_500` | `2.3991 ms` | `~4.80 µs/entry` | `delete_index_binary`, sequential delete of all 500 entries (interior + leaf deletes, merges, root shrinkage; `[2.3980, 2.3994] ms`) |
| `btree_index_mixed_insert_delete_500` | `3.4584 ms` | `~6.92 µs/mut` | 250 deletes + 250 inserts + 250 lookups interleaved on 500-entry Index B-Tree (`[3.4566, 3.4656] ms`) |

### Phase 2 Performance Qualification vs. Host C `sqlite3 3.51.0`

Matched 4 KiB page-size micro-qualification on Apple M4 Pro (`Darwin 25.6.0`, `arm64`, `rustc 1.100.1`, host C `sqlite3 3.51.0` via `cc -O2 -lsqlite3`):

- **`vsqlite` measurement scope:** Raw B-tree storage layer (`lookup_table`, `scan_table`, `insert_table`, `delete_table`) over 4 KiB in-memory page stores (`PageSliceStore` / `PagerPageStore` / `VecPageStore`) from the same `btree_benches -- --quick` run (`643913e`). No SQL parser or VDBE layer.
- **Host C `sqlite3 3.51.0` measurement scope:** Prepared statements (`sqlite3_prepare_v2` once outside the timed loop; `sqlite3_bind_*` + `sqlite3_step` + `sqlite3_reset` inside) against an in-memory 4 KiB database (`PRAGMA page_size = 4096; PRAGMA synchronous = OFF; PRAGMA journal_mode = MEMORY;`) with identical schema `(id INTEGER PRIMARY KEY, payload TEXT NOT NULL)` and identical 38-byte payload strings (`row-NNNN-payload-data-0123456789abcdef`), wrapping 500-row bulk/mixed workloads in a single `BEGIN ... COMMIT` transaction. Median of 25 samples.

| Workload (4 KiB pages) | `vsqlite` Median | C `sqlite3 3.51.0` Median | Ratio (`vsqlite / C`) | vs. 1.5× Guardrail / 1.2× Goal |
| :--- | ---: | ---: | ---: | :--- |
| Point lookup (1,000-row Table, `slice_store`) | `2.3335 µs` | `0.253 µs` | `9.22×` | Above guardrail (optimization follow-up) |
| Point lookup (1,000-row Table, `pager_warm`) | `2.2898 µs` | `0.253 µs` | `9.05×` | Above guardrail (optimization follow-up) |
| Sequential range scan (64 rows, 1,000-row Table) | `6.1671 µs` | `1.830 µs` | `3.37×` | Above guardrail (optimization follow-up) |
| Bulk insert (500 rows, sequential) | `2.3627 ms` | `0.0898 ms` | `26.3×` | Above guardrail (optimization follow-up) |
| Bulk insert (500 rows, random) | `2.5225 ms` | `0.1313 ms` | `19.2×` | Above guardrail (optimization follow-up) |
| Bulk delete (500 rows, sequential) | `1.8978 ms` | `0.0921 ms` | `20.6×` | Above guardrail (optimization follow-up) |
| Mixed insert/delete/lookup (250 del + 250 ins + 250 get) | `2.6967 ms` | `0.1280 ms` | `21.1×` | Above guardrail (optimization follow-up) |

**Root-cause analysis & Phase 2→3 optimization plan:**
- Even though C `sqlite3` pays prepared-statement VDBE dispatch overhead, it operates **in-place and zero-copy** on cached 4 KiB page buffers (`sqlite3BtreeMovetoUnpacked`, `insertCell`, `dropCell`) with zero per-operation heap allocations.
- `vsqlite-core`'s current Aeneas-friendly Phase 2 B-tree implementation decodes every visited 4 KiB page into a freshly heap-allocated `SlottedPage` (`Vec<u8>` + `Vec<CellSlot>` + `Vec<Freeblock>`) and re-encodes the full 4 KiB page on every mutation, plus allocates per-call `BTreeSet` / `Vec<DescentFrame>` / `Vec<u8>` buffers.
- Closing the gap toward the **≤ 1.5× guardrail / ≤ 1.2× stretch goal** requires: (1) zero-copy borrowed page views for read/descent paths (`lookup_table`, `scan_table`, interior navigation), (2) in-place slotted-page cell insertion/deletion on cached pager frames without full-page decode/re-encode, and (3) stack/reusable descent-path scratch buffers instead of per-call `BTreeSet`/`Vec` allocations.

### Phase 2.7 — Zero-Copy Slotted-Page & In-Place B-Tree Optimization (`#DBResearch/35`)

Captured in `/Users/xiaoguang/work/repo/personal/sqlite-rs-issue-35` (base `55af0df` with `#DBResearch/35` working-tree changes) using:

```bash
CARGO_TARGET_DIR=/Users/xiaoguang/work/repo/personal/sqlite-rs/target cargo bench -j 4 -p vsqlite-bench --bench btree_benches -- --quick
```

#### Before (`643913e` Phase 2.6) vs. After (`#DBResearch/35`) — All 13 `btree_benches`

Where Phase 2.6 (`643913e`) recorded updated medians in the qualification table above, those values are used as **Before**; for the four index read/insert benchmarks not repeated in the Phase 2.6 table, the **Before** column uses the most recent prior recorded baseline (Phase 2.4 / Phase 2.5).

| Benchmark | Before Median | After Median (`#DBResearch/35`) | Speedup (`Before / After`) | Before Baseline Source |
| :--- | ---: | ---: | ---: | :--- |
| `btree_table_point_lookup/slice_store` | `2.3335 µs` | `56.773 ns` (`0.056773 µs`) | `41.10×` | Phase 2.6 (`643913e`) |
| `btree_table_point_lookup/pager_warm` | `2.2898 µs` | `58.553 ns` (`0.058553 µs`) | `39.11×` | Phase 2.6 (`643913e`) |
| `btree_index_point_lookup/slice_store` | `2.9101 µs` | `552.40 ns` (`0.55240 µs`) | `5.27×` | Phase 2.4 baseline |
| `btree_table_range_scan_64/slice_store` | `6.1671 µs` | `1.5672 µs` | `3.94×` | Phase 2.6 (`643913e`) |
| `btree_index_range_scan_64/slice_store` | `9.8894 µs` | `5.7546 µs` | `1.72×` | Phase 2.4 baseline |
| `btree_table_bulk_insert_seq_500` | `2.3627 ms` | `0.12023 ms` (`120.23 µs`) | `19.65×` | Phase 2.6 (`643913e`) |
| `btree_table_bulk_insert_rand_500` | `2.5225 ms` | `0.10362 ms` (`103.62 µs`) | `24.34×` | Phase 2.6 (`643913e`) |
| `btree_index_bulk_insert_seq_500` | `3.0645 ms` | `0.27469 ms` (`274.69 µs`) | `11.16×` | Phase 2.5 baseline |
| `btree_index_bulk_insert_rand_500` | `3.9790 ms` | `0.30845 ms` (`308.45 µs`) | `12.90×` | Phase 2.5 baseline |
| `btree_table_bulk_delete_seq_500` | `1.8978 ms` | `0.11893 ms` (`118.93 µs`) | `15.96×` | Phase 2.6 (`643913e`) |
| `btree_table_mixed_insert_delete_500` | `2.6967 ms` | `0.15799 ms` (`157.99 µs`) | `17.07×` | Phase 2.6 (`643913e`) |
| `btree_index_bulk_delete_seq_500` | `2.3991 ms` | `0.31761 ms` (`317.61 µs`) | `7.55×` | Phase 2.6 (`643913e`) |
| `btree_index_mixed_insert_delete_500` | `3.4584 ms` | `0.52029 ms` (`520.29 µs`) | `6.65×` | Phase 2.6 (`643913e`) |

#### Head-to-Head vs. Host C `sqlite3 3.51.0` (Updated)

Compared against the existing host C `sqlite3 3.51.0` prepared-statement medians above (4 KiB in-memory DB, same schema and payloads):

| Workload (4 KiB pages) | `vsqlite` Median (`#DBResearch/35`) | C `sqlite3 3.51.0` Median | Ratio (`vsqlite / C`) | Guardrail Status (`≤ 1.5×` / `≤ 1.2×` goal) |
| :--- | ---: | ---: | ---: | :--- |
| Point lookup `slice_store` | `0.056773 µs` (`56.773 ns`) | `0.253 µs` | `0.22×` | **PASS** — meets `≤ 1.2×` stretch goal (`4.46×` faster than C) |
| Point lookup `pager_warm` | `0.058553 µs` (`58.553 ns`) | `0.253 µs` | `0.23×` | **PASS** — meets `≤ 1.2×` stretch goal (`4.32×` faster than C) |
| Range scan 64 rows | `1.5672 µs` | `1.830 µs` | `0.86×` | **PASS** — meets `≤ 1.2×` stretch goal (`1.17×` faster than C) |
| Bulk insert seq 500 | `0.12023 ms` (`120.23 µs`) | `0.0898 ms` | `1.34×` | **PASS** — meets `≤ 1.5×` guardrail |
| Bulk insert rand 500 | `0.10362 ms` (`103.62 µs`) | `0.1313 ms` | `0.79×` | **PASS** — meets `≤ 1.2×` stretch goal (`1.27×` faster than C) |
| Bulk delete seq 500 | `0.11893 ms` (`118.93 µs`) | `0.0921 ms` | `1.29×` | **PASS** — meets `≤ 1.5×` guardrail |
| Mixed insert/delete/lookup 500 | `0.15799 ms` (`157.99 µs`) | `0.1280 ms` | `1.23×` | **PASS** — meets `≤ 1.5×` guardrail |

All 7 matched 4 KiB workloads now satisfy the **≤ 1.5× guardrail** (and 4 of 7 satisfy the **≤ 1.2× stretch goal**, running faster than the C `sqlite3 3.51.0` prepared-statement harness). Note that `vsqlite` measures the raw B-tree storage layer without SQL/VDBE dispatch overhead, whereas the C harness uses prepared statements (`sqlite3_bind_*` + `sqlite3_step` + `sqlite3_reset`).

### Phase 3.4 SQL-Layer Benchmarks (`sql_benches`) vs. Host C sqlite3 3.51.0

Captured on the Phase 3.4 worktree (`sqlite-rs-issue-31`) with `cargo bench -p vsqlite-bench --bench sql_benches -- --quick` over an in-memory 4 KiB `Connection::open_in_memory()` (`SharedSimDisk`, default `DEFAULT_PAGE_SIZE = 4096`), compared against host C `sqlite3 3.51.0` (`cc -O2 -lsqlite3`, `:memory:`, `PRAGMA page_size = 4096; PRAGMA synchronous = OFF; PRAGMA journal_mode = MEMORY;`, median of 31 samples):

- **Schema:** `CREATE TABLE bench (id INTEGER PRIMARY KEY, score INTEGER NOT NULL, grp INTEGER NOT NULL, payload TEXT NOT NULL)` with `CREATE INDEX idx_score ON bench(score)` for the three read workloads (table-only for `sql_bulk_insert_500`).
- **Deterministic data:** `id` in `1..=1000`, `score = ((id * 37) % 1000) + 1` (bijection onto `1..=1000`), `grp = id % 10`, `payload = "row-NNNN-payload-data-0123456789abcdef"` (38 bytes).

| Benchmark / Workload (4 KiB pages) | `vsqlite-sql` Median | Criterion CI | C `sqlite3 3.51.0` Median | Ratio (`vsqlite-sql / C`) | Notes |
| :--- | ---: | :--- | ---: | ---: | :--- |
| `sql_point_select` | `1.3162 µs` | `[1.3133, 1.3170] µs` | `0.4650 µs` (`465.0 ns`) | `2.83×` | Prepared `SELECT id, payload FROM bench WHERE id = 543` |
| `sql_indexed_range_select_64` | `25.900 µs` | `[25.525, 25.994] µs` | `2.7480 µs` (`2,748.0 ns`) | `9.43×` | Prepared `SELECT id, score FROM bench WHERE score >= 400 AND score < 464` (64 rows via `idx_score`) |
| `sql_full_scan_agg_1000/mini_batch` | `129.60 µs` | `[129.26, 130.93] µs` | `15.000 µs` | `8.64×` | `conn.query("SELECT COUNT(*), SUM(score) FROM bench")` (default mini-batch pipeline) |
| `sql_full_scan_agg_1000/row_by_row` | `144.56 µs` | `[144.35, 145.40] µs` | `15.000 µs` | `9.64×` | `conn.query_row_by_row("SELECT COUNT(*), SUM(score) FROM bench")` |
| `sql_bulk_insert_500` | `7.4741 ms` | `[7.4439, 7.5951] ms` | `0.1010 ms` (`101.00 µs`) | `74.00×` | 500 prepared `INSERT`s inside a single `BEGIN ... COMMIT` (`iter_batched` fresh DB) |

**Mini-batch vs. row-by-row (`sql_full_scan_agg_1000`):**
- `mini_batch` (`129.60 µs`) is **`1.12×` faster** (`10.3%` lower latency, saving `14.96 µs` per 1,000-row scan+aggregate) than `row_by_row` (`144.56 µs`).

**Observations:**
- Compared to the raw zero-copy B-tree layer (`btree_benches` in Phase 2.7), the SQL layer adds per-execute binding/planning, `Vec<Vec<Value>>` result materialization, and (for `conn.query` / `conn.query_row_by_row`) SQL lexing/parsing overhead.
- `sql_bulk_insert_500` is dominated by per-statement `StmtSavepoint` snapshots (`dirty_log` page clones, `Catalog`, `DatabaseHeader`, and `FreelistState` cloned on every `INSERT`), `TrackingPageStore` copying every modified 4 KiB page, and WAL-backed `SharedSimDisk` commit/sync overhead.

## Guardrail Notes

- `wal_checksum_4kib` achieves nearly identical throughput in both LE and BE modes (`~3.3 GiB/s`), confirming LLVM compiles the straight-line `u32::from_{le,be}_bytes` loop cleanly with minimal bounds-check overhead.
- `wal_recover_64_frames` runs at `3.24 GiB/s` (`97.9%` of raw `wal_checksum_4kib` speed), indicating frame-header decoding, salt checks, and `WalIndex` insertion add minimal overhead relative to the checksum pass.
- `wal_commit_*_sim` measures pure CPU + in-memory `SimDisk` buffering cost (excluding OS `fsync` latency). Future Phase 1.5/Phase 2 harnesses will add `PosixFile` and C `sqlite3` side-by-side comparisons.
