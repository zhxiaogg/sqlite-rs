//! Differential tests against upstream C `sqlite3` and exhaustive/boundary tests
//! for `vsqlite-core` varint and 100-byte database header codecs.

use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::header::is_valid_page_size as header_is_valid_page_size;
use vsqlite_core::{
    decode_header, decode_varint, encode_header, encode_varint, is_valid_header, DatabaseHeader,
    Error, SQLITE_HEADER_MAGIC, SQLITE_HEADER_SIZE,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_db_path(label: &str) -> std::path::PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    std::env::temp_dir().join(format!("vsqlite_diff_{pid}_{id}_{label}.db"))
}

fn cleanup_db(path: &std::path::Path) {
    let _ = fs::remove_file(path);
    for suffix in ["-wal", "-shm", "-journal"] {
        let mut s = path.as_os_str().to_os_string();
        s.push(suffix);
        let _ = fs::remove_file(std::path::PathBuf::from(s));
    }
}

fn run_sqlite3_and_read_header(label: &str, sql: &str) -> [u8; SQLITE_HEADER_SIZE] {
    let path = temp_db_path(label);
    cleanup_db(&path);

    let output = Command::new("sqlite3")
        .arg(&path)
        .arg(sql)
        .output()
        .expect("failed to invoke system `sqlite3` binary");

    assert!(
        output.status.success(),
        "sqlite3 failed for {label}: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let bytes = fs::read(&path).expect("failed to read generated sqlite3 db file");
    cleanup_db(&path);

    assert!(
        bytes.len() >= SQLITE_HEADER_SIZE,
        "generated db for {label} was smaller than 100 bytes ({})",
        bytes.len()
    );

    let mut header = [0u8; SQLITE_HEADER_SIZE];
    header.copy_from_slice(&bytes[..SQLITE_HEADER_SIZE]);
    header
}

#[test]
fn varint_boundary_and_special_9th_byte_roundtrip() {
    let cases: &[(u64, usize)] = &[
        (0, 1),
        (1, 1),
        (0x7f, 1),
        (0x80, 2),
        (0x3fff, 2),
        (0x4000, 3),
        (0x1f_ffff, 3),
        (0x20_0000, 4),
        (0x0fff_ffff, 4),
        (0x1000_0000, 5),
        (0x07_ffff_ffff, 5),
        (0x08_0000_0000, 6),
        (0x03ff_ffff_ffff, 6),
        (0x0400_0000_0000, 7),
        (0x01_ffff_ffff_ffff, 7),
        (0x02_0000_0000_0000, 8),
        (0x00ff_ffff_ffff_ffff, 8),
        (0x0100_0000_0000_0000, 9),
        (0x7fff_ffff_ffff_ffff, 9),
        (0x8000_0000_0000_0000, 9),
        (u64::MAX - 1, 9),
        (u64::MAX, 9),
    ];

    for &(value, expected_len) in cases {
        let mut buf = [0xaa; 9];
        let written = encode_varint(value, &mut buf);
        assert_eq!(written, expected_len, "wrong encoded len for {value:#x}");

        // Exact slice
        assert_eq!(decode_varint(&buf[..written]), Ok((value, written)));
        // Full 9-byte buffer with trailing sentinel bytes
        assert_eq!(decode_varint(&buf), Ok((value, written)));

        // Every strict prefix must return UnexpectedEof
        for prefix_len in 0..written {
            assert_eq!(
                decode_varint(&buf[..prefix_len]),
                Err(Error::UnexpectedEof),
                "expected UnexpectedEof for value {value:#x} truncated to {prefix_len} bytes"
            );
        }
    }

    // Special SQLite3 9th-byte check: u64::MAX encodes to 9 bytes of 0xff
    let mut max_buf = [0u8; 9];
    assert_eq!(encode_varint(u64::MAX, &mut max_buf), 9);
    assert_eq!(max_buf, [0xff; 9]);
    assert_eq!(decode_varint(&max_buf), Ok((u64::MAX, 9)));
}

#[test]
fn varint_exhaustive_1_and_2_byte_plus_prng_fuzz() {
    let mut buf = [0u8; 9];
    for v in 0u64..=0x3fff {
        let n = encode_varint(v, &mut buf);
        let expected = if v <= 0x7f { 1 } else { 2 };
        assert_eq!(n, expected);
        assert_eq!(decode_varint(&buf[..n]), Ok((v, n)));
    }

    // Deterministic SplitMix64 fuzz across full 64-bit space
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    for _ in 0..100_000 {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let v = z ^ (z >> 31);

        let n = encode_varint(v, &mut buf);
        assert!((1..=9).contains(&n));
        assert_eq!(decode_varint(&buf[..n]), Ok((v, n)));
    }
}

#[test]
fn varint_non_canonical_and_truncated_buffers() {
    assert_eq!(decode_varint(&[]), Err(Error::UnexpectedEof));
    for len in 1..=8 {
        let buf = vec![0x80u8; len];
        assert_eq!(decode_varint(&buf), Err(Error::UnexpectedEof));
    }
    // Non-canonical 2-byte encoding of 0 (accepted by SQLite3 sqlite3GetVarint)
    assert_eq!(decode_varint(&[0x80, 0x00]), Ok((0, 2)));
    // 9 bytes all 0x80 => 9th byte contributes 0x80 in low 8 bits
    assert_eq!(decode_varint(&[0x80; 9]), Ok((0x80, 9)));
}

#[test]
fn differential_varint_against_c_sqlite3() {
    // Every SQLite3 table B-tree leaf cell stores `rowid` (an `INTEGER PRIMARY KEY`)
    // as a canonical 1..=9 byte big-endian varint of its 64-bit two's-complement bit pattern
    // via C SQLite's `sqlite3PutVarint`. This gives a direct C-SQLite byte-for-byte oracle
    // across all 1..=9 byte boundaries, including the full 8-bit 9th byte.
    let mut values: Vec<u64> = vec![
        0,
        1,
        0x7f,
        0x80,
        0x3fff,
        0x4000,
        0x1f_ffff,
        0x20_0000,
        0x0fff_ffff,
        0x1000_0000,
        0x07_ffff_ffff,
        0x08_0000_0000,
        0x03ff_ffff_ffff,
        0x0400_0000_0000,
        0x01_ffff_ffff_ffff,
        0x02_0000_0000_0000,
        0x00ff_ffff_ffff_ffff,
        0x0100_0000_0000_0000,
        0x0123_4567_89ab_cdef,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0xfedc_ba98_7654_3210,
        u64::MAX - 1,
        u64::MAX,
    ];

    let mut sql = String::from("PRAGMA page_size=4096; CREATE TABLE t(id INTEGER PRIMARY KEY);\n");
    for &u in &values {
        let signed = u as i64;
        sql.push_str(&format!("INSERT INTO t VALUES ({signed});\n"));
    }

    let path = temp_db_path("varint_oracle");
    cleanup_db(&path);

    let output = Command::new("sqlite3")
        .arg(&path)
        .arg(&sql)
        .output()
        .expect("failed to invoke system `sqlite3` binary");
    assert!(
        output.status.success(),
        "sqlite3 failed for varint_oracle: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let bytes = fs::read(&path).expect("failed to read varint_oracle db");
    cleanup_db(&path);

    assert!(bytes.len() >= 8192, "expected at least 2 pages");
    // Page 2 (offset 4096..8192) is table `t`'s B-tree leaf page (page type 0x0d).
    let page2 = &bytes[4096..8192];
    assert_eq!(page2[0], 0x0d, "expected page 2 to be a table B-tree leaf");
    let cell_count = u16::from_be_bytes([page2[3], page2[4]]) as usize;
    assert_eq!(cell_count, values.len());

    // B-tree leaf cells are ordered by signed i64 rowid.
    values.sort_by_key(|&u| u as i64);

    for (idx, &expected_u64) in values.iter().enumerate() {
        let ptr_off = 8 + 2 * idx;
        let cell_off = u16::from_be_bytes([page2[ptr_off], page2[ptr_off + 1]]) as usize;
        // Cell layout: [payload_size: varint][rowid: varint][payload...]
        let (payload_size, payload_varint_len) =
            decode_varint(&page2[cell_off..]).expect("failed to decode cell payload_size varint");
        assert!(payload_size <= 2, "unexpected payload_size {payload_size}");

        let rowid_bytes = &page2[cell_off + payload_varint_len..];
        let (decoded_u64, decoded_len) =
            decode_varint(rowid_bytes).expect("failed to decode C sqlite3 rowid varint");
        assert_eq!(
            decoded_u64, expected_u64,
            "decoded C sqlite3 varint mismatch for {expected_u64:#018x}"
        );

        let mut rust_encoded = [0u8; 9];
        let rust_len = encode_varint(expected_u64, &mut rust_encoded);
        assert_eq!(
            rust_len, decoded_len,
            "varint length mismatch vs C sqlite3 for {expected_u64:#018x}"
        );
        assert_eq!(
            &rust_encoded[..rust_len],
            &rowid_bytes[..decoded_len],
            "exact varint byte mismatch vs C sqlite3 for {expected_u64:#018x}"
        );
    }
}

#[test]
fn differential_header_against_c_sqlite3() {
    struct Case {
        label: &'static str,
        sql: &'static str,
        expected_page_size: u32,
        expected_write_ver: u8,
        expected_read_ver: u8,
        expected_encoding: u32,
    }

    let cases = [
        Case {
            label: "default",
            sql: "CREATE TABLE t(x INTEGER PRIMARY KEY, y TEXT); INSERT INTO t VALUES (1, 'a');",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
        Case {
            label: "ps512",
            sql: "PRAGMA page_size=512; CREATE TABLE t(x);",
            expected_page_size: 512,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
        Case {
            label: "ps1024",
            sql: "PRAGMA page_size=1024; CREATE TABLE t(x);",
            expected_page_size: 1024,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
        Case {
            label: "ps65536",
            sql: "PRAGMA page_size=65536; CREATE TABLE t(x);",
            expected_page_size: 65536,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
        Case {
            label: "wal",
            sql: "PRAGMA journal_mode=WAL; CREATE TABLE t(x);",
            expected_page_size: 4096,
            expected_write_ver: 2,
            expected_read_ver: 2,
            expected_encoding: 1,
        },
        Case {
            label: "utf16le",
            sql: "PRAGMA encoding='UTF-16le'; CREATE TABLE t(x);",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 2,
        },
        Case {
            label: "utf16be",
            sql: "PRAGMA encoding='UTF-16be'; CREATE TABLE t(x);",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 3,
        },
        Case {
            label: "user_version_app_id",
            sql: "PRAGMA user_version=42; PRAGMA application_id=305419896; CREATE TABLE t(x);",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
        Case {
            label: "empty_schemaless_user_version",
            sql: "PRAGMA user_version=42;",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 0,
        },
        Case {
            label: "incremental_vacuum",
            sql: "PRAGMA auto_vacuum=INCREMENTAL; CREATE TABLE t(x);",
            expected_page_size: 4096,
            expected_write_ver: 1,
            expected_read_ver: 1,
            expected_encoding: 1,
        },
    ];

    for case in &cases {
        let raw = run_sqlite3_and_read_header(case.label, case.sql);
        let decoded = decode_header(&raw)
            .unwrap_or_else(|e| panic!("decode_header failed for {}: {e:?}", case.label));

        assert!(is_valid_header(&decoded));
        assert_eq!(decoded.page_size, case.expected_page_size, "{}", case.label);
        assert_eq!(
            decoded.write_version, case.expected_write_ver,
            "{}",
            case.label
        );
        assert_eq!(
            decoded.read_version, case.expected_read_ver,
            "{}",
            case.label
        );
        assert_eq!(
            decoded.text_encoding, case.expected_encoding,
            "{}",
            case.label
        );
        if case.label == "user_version_app_id" {
            assert_eq!(decoded.user_version, 42);
            assert_eq!(decoded.application_id, 0x1234_5678);
        }
        if case.label == "empty_schemaless_user_version" {
            assert_eq!(decoded.schema_format, 0);
            assert_eq!(decoded.text_encoding, 0);
            assert_eq!(decoded.user_version, 42);
        }
        if case.label == "incremental_vacuum" {
            assert!(decoded.largest_root_btree_page > 0);
            assert_eq!(decoded.incremental_vacuum_mode, 1);
        }

        let mut reencoded = [0xffu8; SQLITE_HEADER_SIZE];
        encode_header(&decoded, &mut reencoded).expect("encode_header failed");
        assert_eq!(
            reencoded, raw,
            "byte-for-byte mismatch after decode->encode for {}",
            case.label
        );
    }
}

#[test]
fn header_validation_negative_cases() {
    let valid_hdr = DatabaseHeader {
        page_size: 4096,
        write_version: 1,
        read_version: 1,
        reserved_space: 0,
        file_change_counter: 1,
        database_size_pages: 1,
        first_freelist_trunk_page: 0,
        total_freelist_pages: 0,
        schema_cookie: 1,
        schema_format: 4,
        default_page_cache_size: 0,
        largest_root_btree_page: 0,
        text_encoding: 1,
        user_version: 0,
        incremental_vacuum_mode: 0,
        application_id: 0,
        version_valid_for: 1,
        sqlite_version_number: 3051000,
    };

    let mut raw = [0u8; 100];
    assert_eq!(encode_header(&valid_hdr, &mut raw), Ok(()));
    assert_eq!(decode_header(&raw), Ok(valid_hdr));

    // Short buffers -> UnexpectedEof
    for len in 0..100 {
        assert_eq!(decode_header(&raw[..len]), Err(Error::UnexpectedEof));
    }

    // Corrupt magic
    let mut bad_magic = raw;
    bad_magic[0] ^= 1;
    assert_eq!(decode_header(&bad_magic), Err(Error::InvalidHeader));
    assert_eq!(&raw[..16], &SQLITE_HEADER_MAGIC);

    // Valid & invalid page sizes (explicitly testing `header::is_valid_page_size`)
    for ps in [512u32, 1024, 2048, 4096, 8192, 16384, 32768, 65536] {
        assert!(header_is_valid_page_size(ps));
    }
    for ps in [0u32, 1, 256, 511, 513, 3000, 65535, 131072] {
        assert!(!header_is_valid_page_size(ps));
        let mut h = valid_hdr;
        h.page_size = ps;
        assert_eq!(encode_header(&h, &mut [0u8; 100]), Err(Error::InvalidHeader));
    }

    // Usable page size < 480 (512 - 33 = 479)
    let mut bad_usable = valid_hdr;
    bad_usable.page_size = 512;
    bad_usable.reserved_space = 33;
    assert_eq!(
        encode_header(&bad_usable, &mut [0u8; 100]),
        Err(Error::InvalidHeader)
    );

    // Corrupt payload fractions
    for idx in [21usize, 22, 23] {
        let mut bad = raw;
        bad[idx] = 0;
        assert_eq!(decode_header(&bad), Err(Error::InvalidHeader));
    }

    // Non-zero reserved expansion byte (72..92)
    for idx in 72..92 {
        let mut bad = raw;
        bad[idx] = 1;
        assert_eq!(decode_header(&bad), Err(Error::InvalidHeader));
    }

    // Invalid text encoding & schema format
    // text_encoding == 0 is rejected when schema_format != 0, and accepted when schema_format == 0.
    for bad_enc in [0u32, 4, 99] {
        let mut h = valid_hdr;
        h.text_encoding = bad_enc;
        assert_eq!(encode_header(&h, &mut [0u8; 100]), Err(Error::InvalidHeader));
    }
    let mut schemaless_hdr = valid_hdr;
    schemaless_hdr.schema_format = 0;
    schemaless_hdr.text_encoding = 0;
    let mut schemaless_raw = [0u8; 100];
    assert_eq!(encode_header(&schemaless_hdr, &mut schemaless_raw), Ok(()));
    assert_eq!(decode_header(&schemaless_raw), Ok(schemaless_hdr));

    let mut bad_sfmt = valid_hdr;
    bad_sfmt.schema_format = 5;
    assert_eq!(
        encode_header(&bad_sfmt, &mut [0u8; 100]),
        Err(Error::InvalidHeader)
    );

    // Incremental vacuum invariant: incremental_vacuum_mode != 0 requires largest_root_btree_page != 0
    let mut bad_inc_vac = valid_hdr;
    bad_inc_vac.largest_root_btree_page = 0;
    bad_inc_vac.incremental_vacuum_mode = 1;
    assert_eq!(
        encode_header(&bad_inc_vac, &mut [0u8; 100]),
        Err(Error::InvalidHeader)
    );
    let mut good_inc_vac = valid_hdr;
    good_inc_vac.largest_root_btree_page = 3;
    good_inc_vac.incremental_vacuum_mode = 1;
    let mut good_inc_raw = [0u8; 100];
    assert_eq!(encode_header(&good_inc_vac, &mut good_inc_raw), Ok(()));
    assert_eq!(decode_header(&good_inc_raw), Ok(good_inc_vac));

    // Write/read version invariants (SQLite File Format §1.3.3):
    // write_version == 0 is rejected; write_version > 2 with read_version in 1..=2 is valid (read-only).
    let mut bad_wv = valid_hdr;
    bad_wv.write_version = 0;
    assert_eq!(
        encode_header(&bad_wv, &mut [0u8; 100]),
        Err(Error::InvalidHeader)
    );
    let mut ro_wv = valid_hdr;
    ro_wv.write_version = 3;
    ro_wv.read_version = 1;
    let mut ro_raw = [0u8; 100];
    assert_eq!(encode_header(&ro_wv, &mut ro_raw), Ok(()));
    assert_eq!(decode_header(&ro_raw), Ok(ro_wv));
    for bad_rv in [0u8, 3, 255] {
        let mut h = valid_hdr;
        h.read_version = bad_rv;
        assert_eq!(encode_header(&h, &mut [0u8; 100]), Err(Error::InvalidHeader));
    }
}
