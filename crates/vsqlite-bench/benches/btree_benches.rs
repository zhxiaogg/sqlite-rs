use criterion::{black_box, criterion_group, criterion_main, BatchSize, Criterion};
use vsqlite_core::{
    alloc_cell, delete_index_binary, delete_table, encode_interior_index_cell,
    encode_interior_table_cell, encode_leaf_index_cell, encode_leaf_table_cell, encode_page,
    encode_record, insert_index_binary, insert_table, lookup_index_binary, lookup_table,
    scan_index_binary, scan_table, validate_tree_binary, FreelistState, KeyBound, PageConfig,
    PageKind, PageNo, PageSliceStore, Pager, PagerPageStore, RecordValue, SlottedPage, TreeKind,
    VecPageStore,
};
use vsqlite_vfs::SimDisk;

const PAGE_SIZE: usize = 4096;
const PAGE_SIZE_U32: u32 = 4096;
const ROW_COUNT: i64 = 1000;
const RANGE_LEN: i64 = 64;

struct BTreeFixture {
    image: Vec<u8>,
    page_count: u32,
    table_root: PageNo,
    index_root: PageNo,
}

fn table_row_payload(rowid: i64) -> Vec<u8> {
    let text = format!("row-{rowid:04}-payload-data-0123456789abcdef");
    let values = [RecordValue::Integer(rowid), RecordValue::Text(text.into_bytes())];
    encode_record(&values).expect("encode table record")
}

fn index_key_values(rowid: i64) -> Vec<RecordValue> {
    vec![
        RecordValue::Text(format!("idx-key-{rowid:04}-abcdefghijklmnop").into_bytes()),
        RecordValue::Integer(rowid),
    ]
}

fn index_key_payload(rowid: i64) -> Vec<u8> {
    let values = index_key_values(rowid);
    encode_record(&values).expect("encode index record")
}

fn build_fixture() -> BTreeFixture {
    let cfg_other = PageConfig::new(PAGE_SIZE_U32, 0, false).expect("valid page config");
    let cfg_p1 = PageConfig::new(PAGE_SIZE_U32, 0, true).expect("valid page 1 config");

    // Page 1: empty schema leaf table page (valid placeholder with 100-byte header prefix).
    let page1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).expect("empty page 1");
    let mut pages: Vec<Vec<u8>> = vec![encode_page(&page1).expect("encode page 1")];

    // ---- Table B+Tree (0x05 interior / 0x0D leaf) with 1,000 rows ----
    // Each leaf holds up to 80 rows (~13 leaves) -> height 1 (2 levels).
    let table_leaf_size = 80i64;
    let mut table_leaves: Vec<(u32, i64)> = Vec::new(); // (page_no, max_rowid)
    let mut start = 1i64;
    while start <= ROW_COUNT {
        let end = (start + table_leaf_size - 1).min(ROW_COUNT);
        let mut leaf =
            SlottedPage::new_empty(cfg_other, PageKind::LeafTable, None).expect("table leaf");
        for (idx, rowid) in (start..=end).enumerate() {
            let payload = table_row_payload(rowid);
            let cell = encode_leaf_table_cell(PAGE_SIZE, payload.len() as u64, rowid, &payload, None)
                .expect("encode leaf table cell");
            leaf = alloc_cell(&leaf, idx, &cell).expect("alloc leaf table cell");
        }
        let page_no = (pages.len() + 1) as u32;
        pages.push(encode_page(&leaf).expect("encode table leaf"));
        table_leaves.push((page_no, end));
        start = end + 1;
    }
    assert!(table_leaves.len() >= 2, "table tree must be multi-level");

    let right_most_table = table_leaves.last().expect("at least one leaf").0;
    let mut table_root_page =
        SlottedPage::new_empty(cfg_other, PageKind::InteriorTable, Some(right_most_table))
            .expect("table interior root");
    for (idx, &(child_page, max_rowid)) in table_leaves[..table_leaves.len() - 1]
        .iter()
        .enumerate()
    {
        let cell = encode_interior_table_cell(child_page, max_rowid);
        table_root_page = alloc_cell(&table_root_page, idx, &cell).expect("alloc interior cell");
    }
    let table_root_no = (pages.len() + 1) as u32;
    pages.push(encode_page(&table_root_page).expect("encode table root"));
    let table_root = PageNo::new(table_root_no).expect("non-zero table root");

    // ---- Index B-Tree (0x02 interior / 0x0A leaf) with 1,000 total entries ----
    // Partition 1..=1000 into leaves separated by single exact interior keys
    // so total logical entries (leaves + interior separators) == 1,000.
    let index_leaf_size = 90i64;
    let mut index_children: Vec<u32> = Vec::new();
    let mut index_separators: Vec<i64> = Vec::new();
    let mut cur = 1i64;
    while cur <= ROW_COUNT {
        let end = (cur + index_leaf_size - 1).min(ROW_COUNT);
        let mut leaf =
            SlottedPage::new_empty(cfg_other, PageKind::LeafIndex, None).expect("index leaf");
        for (idx, rowid) in (cur..=end).enumerate() {
            let payload = index_key_payload(rowid);
            let cell = encode_leaf_index_cell(PAGE_SIZE, payload.len() as u64, &payload, None)
                .expect("encode leaf index cell");
            leaf = alloc_cell(&leaf, idx, &cell).expect("alloc leaf index cell");
        }
        let page_no = (pages.len() + 1) as u32;
        pages.push(encode_page(&leaf).expect("encode index leaf"));
        index_children.push(page_no);

        cur = end + 1;
        if cur <= ROW_COUNT {
            // Reserve one key as the interior separator between this leaf and the next.
            index_separators.push(cur);
            cur += 1;
        }
    }
    assert!(
        index_children.len() >= 2 && index_children.len() == index_separators.len() + 1,
        "index tree must be multi-level with exact separator count"
    );

    let right_most_index = *index_children.last().expect("at least one index leaf");
    let mut index_root_page =
        SlottedPage::new_empty(cfg_other, PageKind::InteriorIndex, Some(right_most_index))
            .expect("index interior root");
    for (idx, (&child_page, &sep_rowid)) in index_children[..index_children.len() - 1]
        .iter()
        .zip(index_separators.iter())
        .enumerate()
    {
        let payload = index_key_payload(sep_rowid);
        let cell = encode_interior_index_cell(
            PAGE_SIZE,
            child_page,
            payload.len() as u64,
            &payload,
            None,
        )
        .expect("encode interior index cell");
        index_root_page =
            alloc_cell(&index_root_page, idx, &cell).expect("alloc interior index cell");
    }
    let index_root_no = (pages.len() + 1) as u32;
    pages.push(encode_page(&index_root_page).expect("encode index root"));
    let index_root = PageNo::new(index_root_no).expect("non-zero index root");

    let page_count = pages.len() as u32;
    let mut image = Vec::with_capacity(pages.len() * PAGE_SIZE);
    for p in pages {
        assert_eq!(p.len(), PAGE_SIZE);
        image.extend_from_slice(&p);
    }

    // Sanity-check both trees once during fixture construction.
    let mut store = PageSliceStore::new(&image, PAGE_SIZE, PAGE_SIZE).expect("slice store");
    let vt = validate_tree_binary(&mut store, table_root, vsqlite_core::TreeKind::Table)
        .expect("valid table tree");
    assert!(vt.height >= 1);
    assert_eq!(vt.entry_count, ROW_COUNT as usize);

    let vi = validate_tree_binary(&mut store, index_root, vsqlite_core::TreeKind::Index)
        .expect("valid index tree");
    assert!(vi.height >= 1);
    assert_eq!(vi.entry_count, ROW_COUNT as usize);

    BTreeFixture {
        image,
        page_count,
        table_root,
        index_root,
    }
}

fn bench_table_point_lookup(c: &mut Criterion) {
    let fixture = build_fixture();
    let target_rowid = 543i64;

    let mut group = c.benchmark_group("btree_table_point_lookup");

    group.bench_function("slice_store", |b| {
        let mut store =
            PageSliceStore::new(&fixture.image, PAGE_SIZE, PAGE_SIZE).expect("slice store");
        b.iter(|| {
            let found = lookup_table(&mut store, fixture.table_root, black_box(target_rowid))
                .expect("lookup table");
            black_box(found);
        });
    });

    group.bench_function("pager_warm", |b| {
        let disk = SimDisk::from_bytes(&fixture.image);
        let cache_pages = (fixture.page_count as usize).max(32);
        let mut pager = Pager::new(disk, PAGE_SIZE, cache_pages).expect("create pager");
        pager.begin_read().expect("begin read");
        {
            let mut store =
                PagerPageStore::new(&mut pager, fixture.page_count, PAGE_SIZE).expect("pager store");
            // Warm the cache on the lookup path before timing.
            let warm = lookup_table(&mut store, fixture.table_root, target_rowid)
                .expect("warm lookup table");
            assert!(warm.is_some());
        }
        let mut store =
            PagerPageStore::new(&mut pager, fixture.page_count, PAGE_SIZE).expect("pager store");
        b.iter(|| {
            let found = lookup_table(&mut store, fixture.table_root, black_box(target_rowid))
                .expect("lookup table warm");
            black_box(found);
        });
    });

    group.finish();
}

fn bench_index_point_lookup(c: &mut Criterion) {
    let fixture = build_fixture();
    let target_key = index_key_values(543);

    let mut group = c.benchmark_group("btree_index_point_lookup");
    group.bench_function("slice_store", |b| {
        let mut store =
            PageSliceStore::new(&fixture.image, PAGE_SIZE, PAGE_SIZE).expect("slice store");
        b.iter(|| {
            let found = lookup_index_binary(
                &mut store,
                fixture.index_root,
                black_box(target_key.as_slice()),
            )
            .expect("lookup index");
            black_box(found);
        });
    });
    group.finish();
}

fn bench_table_range_scan_64(c: &mut Criterion) {
    let fixture = build_fixture();
    let lo = 400i64;
    let hi = lo + RANGE_LEN - 1;

    let mut group = c.benchmark_group("btree_table_range_scan_64");
    group.bench_function("slice_store", |b| {
        let mut store =
            PageSliceStore::new(&fixture.image, PAGE_SIZE, PAGE_SIZE).expect("slice store");
        // Verify exact row count outside hot loop.
        let check = scan_table(
            &mut store,
            fixture.table_root,
            KeyBound::Included(lo),
            KeyBound::Included(hi),
        )
        .expect("scan table check");
        assert_eq!(check.len(), RANGE_LEN as usize);

        b.iter(|| {
            let rows = scan_table(
                &mut store,
                fixture.table_root,
                black_box(KeyBound::Included(lo)),
                black_box(KeyBound::Included(hi)),
            )
            .expect("scan table");
            black_box(rows.len());
        });
    });
    group.finish();
}

fn bench_index_range_scan_64(c: &mut Criterion) {
    let fixture = build_fixture();
    let lo_key = index_key_values(400);
    let hi_key = index_key_values(400 + RANGE_LEN - 1);

    let mut group = c.benchmark_group("btree_index_range_scan_64");
    group.bench_function("slice_store", |b| {
        let mut store =
            PageSliceStore::new(&fixture.image, PAGE_SIZE, PAGE_SIZE).expect("slice store");
        // Verify exact entry count outside hot loop.
        let check = scan_index_binary(
            &mut store,
            fixture.index_root,
            KeyBound::Included(lo_key.as_slice()),
            KeyBound::Included(hi_key.as_slice()),
        )
        .expect("scan index check");
        assert_eq!(check.len(), RANGE_LEN as usize);

        b.iter(|| {
            let entries = scan_index_binary(
                &mut store,
                fixture.index_root,
                black_box(KeyBound::Included(lo_key.as_slice())),
                black_box(KeyBound::Included(hi_key.as_slice())),
            )
            .expect("scan index");
            black_box(entries.len());
        });
    });
    group.finish();
}

const BULK_INSERT_COUNT: usize = 500;

fn empty_store_for_insert(kind: PageKind) -> (VecPageStore, FreelistState, PageNo) {
    let cfg_p1 = PageConfig::new(PAGE_SIZE_U32, 0, true).expect("page 1 config");
    let cfg = PageConfig::new(PAGE_SIZE_U32, 0, false).expect("page config");
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).expect("empty page 1");
    let root = SlottedPage::new_empty(cfg, kind, None).expect("empty root");
    let pages = vec![
        encode_page(&p1).expect("encode page 1"),
        encode_page(&root).expect("encode root"),
    ];
    let store = VecPageStore::from_pages(pages, PAGE_SIZE).expect("VecPageStore");
    let freelist = FreelistState::new(0, 0, 2);
    let root_no = PageNo::new(2).expect("non-zero root");
    (store, freelist, root_no)
}

fn shuffled_rowids(count: usize) -> Vec<i64> {
    let mut ids: Vec<i64> = (1..=count as i64).collect();
    let mut state = 0x5EED_CAFE_BABE_1234u64;
    for i in (1..ids.len()).rev() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let j = (state as usize) % (i + 1);
        ids.swap(i, j);
    }
    ids
}

fn bench_table_bulk_insert_seq_500(c: &mut Criterion) {
    let payloads: Vec<(i64, Vec<u8>)> = (1..=BULK_INSERT_COUNT as i64)
        .map(|id| (id, table_row_payload(id)))
        .collect();

    c.bench_function("btree_table_bulk_insert_seq_500", |b| {
        b.iter(|| {
            let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafTable);
            for (rowid, payload) in &payloads {
                let out = insert_table(&mut store, &mut fl, root, *rowid, payload)
                    .expect("insert_table seq");
                black_box(out);
            }
            black_box(fl.page_count);
        });
    });
}

fn bench_table_bulk_insert_rand_500(c: &mut Criterion) {
    let payloads: Vec<(i64, Vec<u8>)> = shuffled_rowids(BULK_INSERT_COUNT)
        .into_iter()
        .map(|id| (id, table_row_payload(id)))
        .collect();

    c.bench_function("btree_table_bulk_insert_rand_500", |b| {
        b.iter(|| {
            let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafTable);
            for (rowid, payload) in &payloads {
                let out = insert_table(&mut store, &mut fl, root, *rowid, payload)
                    .expect("insert_table rand");
                black_box(out);
            }
            black_box(fl.page_count);
        });
    });
}

fn bench_index_bulk_insert_seq_500(c: &mut Criterion) {
    let payloads: Vec<Vec<u8>> = (1..=BULK_INSERT_COUNT as i64)
        .map(index_key_payload)
        .collect();

    c.bench_function("btree_index_bulk_insert_seq_500", |b| {
        b.iter(|| {
            let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafIndex);
            for payload in &payloads {
                let out = insert_index_binary(&mut store, &mut fl, root, payload)
                    .expect("insert_index_binary seq");
                black_box(out);
            }
            black_box(fl.page_count);
        });
    });
}

fn bench_index_bulk_insert_rand_500(c: &mut Criterion) {
    let payloads: Vec<Vec<u8>> = shuffled_rowids(BULK_INSERT_COUNT)
        .into_iter()
        .map(index_key_payload)
        .collect();

    c.bench_function("btree_index_bulk_insert_rand_500", |b| {
        b.iter(|| {
            let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafIndex);
            for payload in &payloads {
                let out = insert_index_binary(&mut store, &mut fl, root, payload)
                    .expect("insert_index_binary rand");
                black_box(out);
            }
            black_box(fl.page_count);
        });
    });
}

fn populated_table_store(count: usize) -> (VecPageStore, FreelistState, PageNo) {
    let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafTable);
    for id in 1..=count as i64 {
        let payload = table_row_payload(id);
        insert_table(&mut store, &mut fl, root, id, &payload).expect("seed table row");
    }
    let validated = validate_tree_binary(&mut store, root, TreeKind::Table)
        .expect("seeded table tree valid");
    assert!(validated.height >= 1, "seeded table tree must be multi-level");
    assert_eq!(validated.entry_count, count);
    (store, fl, root)
}

fn populated_index_store(count: usize) -> (VecPageStore, FreelistState, PageNo) {
    let (mut store, mut fl, root) = empty_store_for_insert(PageKind::LeafIndex);
    for id in 1..=count as i64 {
        let payload = index_key_payload(id);
        insert_index_binary(&mut store, &mut fl, root, &payload).expect("seed index entry");
    }
    let validated = validate_tree_binary(&mut store, root, TreeKind::Index)
        .expect("seeded index tree valid");
    assert!(validated.height >= 1, "seeded index tree must be multi-level");
    assert_eq!(validated.entry_count, count);
    (store, fl, root)
}

fn bench_table_bulk_delete_seq_500(c: &mut Criterion) {
    let (base_store, base_fl, root) = populated_table_store(BULK_INSERT_COUNT);

    c.bench_function("btree_table_bulk_delete_seq_500", |b| {
        b.iter_batched(
            || (base_store.clone(), base_fl),
            |(mut store, mut fl)| {
                for rowid in 1..=BULK_INSERT_COUNT as i64 {
                    let out = delete_table(&mut store, &mut fl, root, rowid)
                        .expect("delete_table seq");
                    black_box(out);
                }
                black_box(fl.total_free);
            },
            BatchSize::SmallInput,
        );
    });
}

fn bench_table_mixed_insert_delete_500(c: &mut Criterion) {
    let (base_store, base_fl, root) = populated_table_store(BULK_INSERT_COUNT);
    let half = BULK_INSERT_COUNT / 2;
    let del_ids: Vec<i64> = shuffled_rowids(BULK_INSERT_COUNT)
        .into_iter()
        .take(half)
        .collect();
    let ins_rows: Vec<(i64, Vec<u8>)> = (0..half as i64)
        .map(|i| {
            let id = BULK_INSERT_COUNT as i64 + 1 + i;
            (id, table_row_payload(id))
        })
        .collect();

    c.bench_function("btree_table_mixed_insert_delete_500", |b| {
        b.iter_batched(
            || (base_store.clone(), base_fl),
            |(mut store, mut fl)| {
                for i in 0..half {
                    let del_out = delete_table(&mut store, &mut fl, root, del_ids[i])
                        .expect("mixed delete_table");
                    black_box(del_out);
                    let (ins_id, ref payload) = ins_rows[i];
                    let ins_out = insert_table(&mut store, &mut fl, root, ins_id, payload)
                        .expect("mixed insert_table");
                    black_box(ins_out);
                    let found = lookup_table(&mut store, root, ins_id)
                        .expect("mixed lookup_table");
                    black_box(found);
                }
                black_box(fl.total_free);
            },
            BatchSize::SmallInput,
        );
    });
}

fn bench_index_bulk_delete_seq_500(c: &mut Criterion) {
    let (base_store, base_fl, root) = populated_index_store(BULK_INSERT_COUNT);
    let keys: Vec<Vec<RecordValue>> = (1..=BULK_INSERT_COUNT as i64)
        .map(index_key_values)
        .collect();

    c.bench_function("btree_index_bulk_delete_seq_500", |b| {
        b.iter_batched(
            || (base_store.clone(), base_fl),
            |(mut store, mut fl)| {
                for key in &keys {
                    let out = delete_index_binary(&mut store, &mut fl, root, key.as_slice())
                        .expect("delete_index_binary seq");
                    black_box(out);
                }
                black_box(fl.total_free);
            },
            BatchSize::SmallInput,
        );
    });
}

fn bench_index_mixed_insert_delete_500(c: &mut Criterion) {
    let (base_store, base_fl, root) = populated_index_store(BULK_INSERT_COUNT);
    let half = BULK_INSERT_COUNT / 2;
    let del_keys: Vec<Vec<RecordValue>> = shuffled_rowids(BULK_INSERT_COUNT)
        .into_iter()
        .take(half)
        .map(index_key_values)
        .collect();
    let ins_entries: Vec<(Vec<u8>, Vec<RecordValue>)> = (0..half as i64)
        .map(|i| {
            let id = BULK_INSERT_COUNT as i64 + 1 + i;
            (index_key_payload(id), index_key_values(id))
        })
        .collect();

    c.bench_function("btree_index_mixed_insert_delete_500", |b| {
        b.iter_batched(
            || (base_store.clone(), base_fl),
            |(mut store, mut fl)| {
                for i in 0..half {
                    let del_out =
                        delete_index_binary(&mut store, &mut fl, root, del_keys[i].as_slice())
                            .expect("mixed delete_index_binary");
                    black_box(del_out);
                    let (ref payload, ref key) = ins_entries[i];
                    let ins_out = insert_index_binary(&mut store, &mut fl, root, payload)
                        .expect("mixed insert_index_binary");
                    black_box(ins_out);
                    let found = lookup_index_binary(&mut store, root, key.as_slice())
                        .expect("mixed lookup_index_binary");
                    black_box(found);
                }
                black_box(fl.total_free);
            },
            BatchSize::SmallInput,
        );
    });
}

criterion_group!(
    btree_benches,
    bench_table_point_lookup,
    bench_index_point_lookup,
    bench_table_range_scan_64,
    bench_index_range_scan_64,
    bench_table_bulk_insert_seq_500,
    bench_table_bulk_insert_rand_500,
    bench_index_bulk_insert_seq_500,
    bench_index_bulk_insert_rand_500,
    bench_table_bulk_delete_seq_500,
    bench_table_mixed_insert_delete_500,
    bench_index_bulk_delete_seq_500,
    bench_index_mixed_insert_delete_500,
);
criterion_main!(btree_benches);
