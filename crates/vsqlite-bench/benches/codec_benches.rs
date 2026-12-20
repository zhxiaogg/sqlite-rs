use criterion::{black_box, criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use vsqlite_core::{
    decode_header, decode_record, decode_varint, encode_header, encode_record, encode_varint,
    wal_checksum, DatabaseHeader, RecordValue, WalChecksumEndian, SQLITE_HEADER_SIZE,
};

const VARINT_SAMPLES: &[(&str, u64)] = &[
    ("1_byte", 0x7f),
    ("2_byte", 0x3fff),
    ("4_byte", 0x0fff_ffff),
    ("9_byte", u64::MAX),
];

fn sample_header() -> DatabaseHeader {
    DatabaseHeader {
        page_size: 4096,
        write_version: 2,
        read_version: 2,
        reserved_space: 0,
        file_change_counter: 42,
        database_size_pages: 128,
        first_freelist_trunk_page: 0,
        total_freelist_pages: 0,
        schema_cookie: 7,
        schema_format: 4,
        default_page_cache_size: 0,
        largest_root_btree_page: 0,
        text_encoding: 1,
        user_version: 0,
        incremental_vacuum_mode: 0,
        application_id: 0,
        version_valid_for: 42,
        sqlite_version_number: 3_051_000,
    }
}

fn sample_page_4kib() -> Vec<u8> {
    let mut page = vec![0u8; 4096];
    for (i, byte) in page.iter_mut().enumerate() {
        *byte = (i.wrapping_mul(37).wrapping_add(13) & 0xff) as u8;
    }
    page
}

fn bench_varint_encode(c: &mut Criterion) {
    let mut group = c.benchmark_group("varint_encode");
    for &(label, value) in VARINT_SAMPLES {
        let mut buf = [0u8; 9];
        group.bench_with_input(BenchmarkId::from_parameter(label), &value, |b, &v| {
            b.iter(|| {
                let n = encode_varint(black_box(v), black_box(&mut buf));
                black_box(n);
            });
        });
    }
    group.finish();
}

fn bench_varint_decode(c: &mut Criterion) {
    let mut group = c.benchmark_group("varint_decode");
    for &(label, value) in VARINT_SAMPLES {
        let mut encoded = [0u8; 9];
        let len = encode_varint(value, &mut encoded);
        let slice = &encoded[..len];
        group.bench_with_input(BenchmarkId::from_parameter(label), slice, |b, input| {
            b.iter(|| {
                let decoded = decode_varint(black_box(input)).expect("valid varint");
                black_box(decoded);
            });
        });
    }
    group.finish();
}

fn bench_header_codec(c: &mut Criterion) {
    let header = sample_header();
    let mut encoded = [0u8; SQLITE_HEADER_SIZE];
    encode_header(&header, &mut encoded).expect("valid header");

    c.bench_function("header_decode", |b| {
        b.iter(|| {
            let decoded = decode_header(black_box(&encoded)).expect("valid header bytes");
            black_box(decoded);
        });
    });

    c.bench_function("header_encode", |b| {
        let mut out = [0u8; SQLITE_HEADER_SIZE];
        b.iter(|| {
            encode_header(black_box(&header), black_box(&mut out)).expect("encode header");
            black_box(out[0]);
        });
    });
}

fn bench_wal_checksum_4kib(c: &mut Criterion) {
    let page = sample_page_4kib();
    let init = (0x1234_5678u32, 0x9abc_def0u32);

    let mut group = c.benchmark_group("wal_checksum_4kib");
    group.throughput(Throughput::Bytes(page.len() as u64));

    for &(label, endian) in &[
        ("le", WalChecksumEndian::LittleEndian),
        ("be", WalChecksumEndian::BigEndian),
    ] {
        group.bench_with_input(BenchmarkId::from_parameter(label), &page, |b, data| {
            b.iter(|| {
                let sum = wal_checksum(black_box(data), black_box(init), endian)
                    .expect("4 KiB is 8-byte aligned");
                black_box(sum);
            });
        });
    }
    group.finish();
}

fn sample_record() -> Vec<RecordValue> {
    vec![
        RecordValue::Null,
        RecordValue::Integer(42),
        RecordValue::Integer(1_234_567_890_123),
        RecordValue::Real(std::f64::consts::PI.to_bits()),
        RecordValue::Text(b"sqlite-rs verified record".to_vec()),
        RecordValue::Blob(vec![0xde, 0xad, 0xbe, 0xef, 0x01, 0x02, 0x03, 0x04]),
    ]
}

fn bench_record_codec(c: &mut Criterion) {
    let record = sample_record();
    let encoded = encode_record(&record).expect("valid record");

    c.bench_function("record_encode", |b| {
        b.iter(|| {
            let bytes = encode_record(black_box(&record)).expect("encode record");
            black_box(bytes);
        });
    });

    c.bench_function("record_decode", |b| {
        b.iter(|| {
            let decoded = decode_record(black_box(&encoded)).expect("decode record");
            black_box(decoded);
        });
    });
}

criterion_group!(
    codec_benches,
    bench_varint_encode,
    bench_varint_decode,
    bench_header_codec,
    bench_wal_checksum_4kib,
    bench_record_codec,
);
criterion_main!(codec_benches);
