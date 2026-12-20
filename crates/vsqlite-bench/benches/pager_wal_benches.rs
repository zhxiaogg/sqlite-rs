use criterion::{black_box, criterion_group, criterion_main, BatchSize, Criterion, Throughput};
use vsqlite_core::{
    recover_wal, PageNo, Pager, WalChecksumEndian, WalWriter, WAL_FRAME_HEADER_SIZE,
    WAL_HEADER_SIZE,
};
use vsqlite_vfs::SimDisk;

const PAGE_SIZE: usize = 4096;
const PAGE_SIZE_U32: u32 = 4096;

fn sample_page(seed: u8) -> Vec<u8> {
    let mut page = vec![0u8; PAGE_SIZE];
    for (i, byte) in page.iter_mut().enumerate() {
        *byte = (i.wrapping_mul(31).wrapping_add(seed as usize) & 0xff) as u8;
    }
    page
}

fn build_wal_with_frames(frame_count: usize) -> Vec<u8> {
    let mut writer = WalWriter::create(
        SimDisk::new(),
        PAGE_SIZE_U32,
        1,
        0x1122_3344,
        0x5566_7788,
        WalChecksumEndian::LittleEndian,
    )
    .expect("create wal writer");

    for i in 0..frame_count {
        let page_no = PageNo::new((i as u32) + 1).expect("non-zero page no");
        let page = sample_page((i & 0xff) as u8);
        let batch = [(page_no, page.as_slice())];
        writer
            .commit_frames(&batch, (i as u32) + 1)
            .expect("commit frame");
    }
    writer.into_file().durable_bytes().to_vec()
}

fn bench_pager_cache_hit_4kib(c: &mut Criterion) {
    let page_no = PageNo::new(1).expect("non-zero page no");
    let db = SimDisk::from_bytes(&sample_page(1));
    let mut pager = Pager::new(db, PAGE_SIZE, 16).expect("create pager");
    pager.begin_read().expect("begin read");
    let slot = pager.read_page(page_no).expect("warm cache");
    pager.unpin(slot).expect("unpin warmed slot");

    let mut group = c.benchmark_group("pager_cache_hit_4kib");
    group.throughput(Throughput::Bytes(PAGE_SIZE as u64));
    group.bench_function("warm_read", |b| {
        b.iter(|| {
            let id = pager.read_page(black_box(page_no)).expect("cache hit");
            let first = pager.page_bytes(id).expect("page bytes")[0];
            black_box(first);
            pager.unpin(id).expect("unpin slot");
        });
    });
    group.finish();
}

fn bench_wal_commit_sim(c: &mut Criterion) {
    let page_1 = sample_page(7);
    let pages_16: Vec<(PageNo, Vec<u8>)> = (1u32..=16)
        .map(|n| {
            (
                PageNo::new(n).expect("non-zero page no"),
                sample_page(n as u8),
            )
        })
        .collect();
    let page_refs_16: Vec<(PageNo, &[u8])> =
        pages_16.iter().map(|(p, b)| (*p, b.as_slice())).collect();

    let mut group_1 = c.benchmark_group("wal_commit_1_page_sim");
    group_1.throughput(Throughput::Bytes(PAGE_SIZE as u64));
    group_1.bench_function("commit", |b| {
        b.iter_batched(
            || {
                WalWriter::create(
                    SimDisk::new(),
                    PAGE_SIZE_U32,
                    1,
                    0x1122_3344,
                    0x5566_7788,
                    WalChecksumEndian::LittleEndian,
                )
                .expect("create wal writer")
            },
            |mut writer| {
                let page_no = PageNo::new(1).expect("non-zero page no");
                let batch = [(page_no, page_1.as_slice())];
                writer
                    .commit_frames(black_box(&batch), 1)
                    .expect("commit 1 page");
                black_box(writer.frame_count());
            },
            BatchSize::SmallInput,
        );
    });
    group_1.finish();

    let mut group_16 = c.benchmark_group("wal_commit_16_pages_sim");
    group_16.throughput(Throughput::Bytes((16 * PAGE_SIZE) as u64));
    group_16.bench_function("commit", |b| {
        b.iter_batched(
            || {
                WalWriter::create(
                    SimDisk::new(),
                    PAGE_SIZE_U32,
                    1,
                    0x1122_3344,
                    0x5566_7788,
                    WalChecksumEndian::LittleEndian,
                )
                .expect("create wal writer")
            },
            |mut writer| {
                writer
                    .commit_frames(black_box(&page_refs_16), 16)
                    .expect("commit 16 pages");
                black_box(writer.frame_count());
            },
            BatchSize::SmallInput,
        );
    });
    group_16.finish();
}

fn bench_wal_recover_64_frames(c: &mut Criterion) {
    let wal_bytes = build_wal_with_frames(64);
    let expected_len = WAL_HEADER_SIZE + 64 * (WAL_FRAME_HEADER_SIZE + PAGE_SIZE);
    assert_eq!(wal_bytes.len(), expected_len);

    let mut group = c.benchmark_group("wal_recover_64_frames");
    group.throughput(Throughput::Bytes(wal_bytes.len() as u64));
    group.bench_function("scan", |b| {
        b.iter(|| {
            let recovery = recover_wal(black_box(&wal_bytes));
            black_box(recovery.mx_frame);
        });
    });
    group.finish();
}

criterion_group!(
    pager_wal_benches,
    bench_pager_cache_hit_4kib,
    bench_wal_commit_sim,
    bench_wal_recover_64_frames,
);
criterion_main!(pager_wal_benches);
