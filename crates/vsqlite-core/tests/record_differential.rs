//! Record payload differential tests against the local C `sqlite3` binary.

use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    Error, RecordValue, decode_record, decode_varint, encode_record, integer_serial_type,
    serial_type_content_size,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn sqlite_row_record(label: &str, sql: &str) -> Vec<u8> {
    sqlite_row_record_in_table(label, "v", sql)
}

fn sqlite_row_record_in_table(label: &str, columns: &str, sql: &str) -> Vec<u8> {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "vsqlite_record_{}_{}_{}.db",
        std::process::id(),
        id,
        label
    ));
    let _ = fs::remove_file(&path);
    let output = Command::new("sqlite3")
        .arg(&path)
        .arg(format!(
            "PRAGMA page_size=4096; PRAGMA encoding='UTF-8'; CREATE TABLE t({columns}); INSERT INTO t VALUES ({sql});"
        ))
        .output()
        .expect("failed to execute local sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = fs::read(&path).unwrap();
    let _ = fs::remove_file(&path);
    assert_eq!(&bytes[16..18], &[0x10, 0x00]);
    let page = &bytes[4096..8192];
    assert_eq!(page[0], 0x0d, "expected one-row table leaf");
    assert_eq!(u16::from_be_bytes([page[3], page[4]]), 1);
    let cell = u16::from_be_bytes([page[8], page[9]]) as usize;
    let (payload_size, payload_len_size) = decode_varint(&page[cell..]).unwrap();
    let (_, rowid_len) = decode_varint(&page[cell + payload_len_size..]).unwrap();
    let start = cell + payload_len_size + rowid_len;
    let end = start + payload_size as usize;
    assert!(end <= page.len());
    page[start..end].to_vec()
}

fn check_sqlite_value(label: &str, sql: &str, expected: RecordValue) {
    let raw = sqlite_row_record(label, sql);
    let values = decode_record(&raw).unwrap_or_else(|e| panic!("{label}: {e:?}; raw={raw:02x?}"));
    assert_eq!(values, vec![expected.clone()], "{label}");
    assert_eq!(encode_record(&values).unwrap(), raw, "{label}");
    assert_eq!(encode_record(&[expected]).unwrap(), raw, "{label}");
}

#[test]
fn sqlite_cli_is_available() {
    let output = Command::new("sqlite3").arg("--version").output().unwrap();
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).starts_with("3."));
}

#[test]
fn serial_type_sizes_and_integer_classification() {
    let sizes = [0, 1, 2, 3, 4, 6, 8, 8, 0, 0];
    for (st, size) in sizes.into_iter().enumerate() {
        assert_eq!(serial_type_content_size(st as u64), Ok(size));
    }
    assert_eq!(serial_type_content_size(7), Ok(8));
    assert_eq!(serial_type_content_size(10), Err(Error::Corrupt));
    assert_eq!(serial_type_content_size(11), Err(Error::Corrupt));
    for st in 12..1000u64 {
        let expected = if st % 2 == 0 {
            (st - 12) / 2
        } else {
            (st - 13) / 2
        };
        assert_eq!(serial_type_content_size(st), Ok(expected as usize));
    }

    let cases = [
        (i64::MIN, 6),
        (-140_737_488_355_329, 6),
        (-140_737_488_355_328, 5),
        (-2_147_483_649, 5),
        (-2_147_483_648, 4),
        (-8_388_609, 4),
        (-8_388_608, 3),
        (-32_769, 3),
        (-32_768, 2),
        (-129, 2),
        (-128, 1),
        (-1, 1),
        (0, 8),
        (1, 9),
        (2, 1),
        (127, 1),
        (128, 2),
        (32_767, 2),
        (32_768, 3),
        (8_388_607, 3),
        (8_388_608, 4),
        (2_147_483_647, 4),
        (2_147_483_648, 5),
        (140_737_488_355_327, 5),
        (140_737_488_355_328, 6),
        (i64::MAX, 6),
    ];
    for (value, st) in cases {
        assert_eq!(integer_serial_type(value), st, "{value}");
        let raw = encode_record(&[RecordValue::Integer(value)]).unwrap();
        assert_eq!(decode_record(&raw), Ok(vec![RecordValue::Integer(value)]));
    }
}

#[test]
fn differential_integer_real_blob_and_text_records() {
    let integers = [
        i64::MIN,
        -140_737_488_355_329,
        -140_737_488_355_328,
        -2_147_483_649,
        -2_147_483_648,
        -8_388_609,
        -8_388_608,
        -32_769,
        -32_768,
        -129,
        -128,
        -1,
        0,
        1,
        2,
        127,
        128,
        32_767,
        32_768,
        8_388_607,
        8_388_608,
        2_147_483_647,
        2_147_483_648,
        140_737_488_355_327,
        140_737_488_355_328,
        i64::MAX,
    ];
    for value in integers {
        check_sqlite_value("integer", &value.to_string(), RecordValue::Integer(value));
    }
    for (label, sql, value) in [
        ("positive", "1.5", 1.5f64),
        ("negative", "-2.25", -2.25f64),
        ("signed_zero", "-0.0", -0.0f64),
        ("small", "2.5e-300", 2.5e-300f64),
        ("large", "1.25e300", 1.25e300f64),
        ("infinity", "1e999", f64::INFINITY),
    ] {
        check_sqlite_value(label, sql, RecordValue::Real(value.to_bits()));
    }
    for (label, sql, bytes) in [
        ("empty_blob", "x''", vec![]),
        (
            "blob",
            "x'00010f10ff7f80'",
            vec![0, 1, 15, 16, 255, 127, 128],
        ),
        ("zero_blob", "zeroblob(33)", vec![0; 33]),
    ] {
        check_sqlite_value(label, sql, RecordValue::Blob(bytes));
    }
    for (label, sql, bytes) in [
        ("empty_text", "''", vec![]),
        ("ascii_text", "'hello SQLite'", b"hello SQLite".to_vec()),
        ("utf8_text", "'δ水🙂'", "δ水🙂".as_bytes().to_vec()),
    ] {
        check_sqlite_value(label, sql, RecordValue::Text(bytes));
    }
    check_sqlite_value("null", "NULL", RecordValue::Null);
}

#[test]
fn differential_multi_column_records() {
    let raw = sqlite_row_record_in_table(
        "multiple",
        "a, b, c, d, e, f, g",
        "NULL, 0, 1, -8388609, 1.5, x'00ff', 'δ🙂'",
    );
    let expected = vec![
        RecordValue::Null,
        RecordValue::Integer(0),
        RecordValue::Integer(1),
        RecordValue::Integer(-8_388_609),
        RecordValue::Real(1.5f64.to_bits()),
        RecordValue::Blob(vec![0, 255]),
        RecordValue::Text("δ🙂".as_bytes().to_vec()),
    ];
    assert_eq!(decode_record(&raw), Ok(expected.clone()));
    assert_eq!(encode_record(&expected), Ok(raw));
}

#[test]
fn canonical_header_and_large_content_roundtrips() {
    assert_eq!(encode_record(&[]), Ok(vec![1]));
    assert_eq!(decode_record(&[1]), Ok(vec![]));
    let nulls = vec![RecordValue::Null; 130];
    let raw = encode_record(&nulls).unwrap();
    assert_eq!(&raw[..2], &[0x81, 0x04]);
    assert_eq!(decode_record(&raw), Ok(nulls));
    let long_text = vec![RecordValue::Text(vec![b'x'; 30_000])];
    let raw = encode_record(&long_text).unwrap();
    assert_eq!(decode_record(&raw), Ok(long_text));
}

#[test]
fn malformed_truncated_and_noncanonical_records() {
    for bytes in [vec![], vec![0x80], vec![0x80; 8]] {
        assert_eq!(decode_record(&bytes), Err(Error::UnexpectedEof));
    }
    for bytes in [
        vec![0],
        vec![2],
        vec![0x80, 0],
        vec![0x80, 1],
        vec![0x81, 0],
        vec![1, 0],
        vec![2, 0, 0],
        vec![2, 1],
        vec![2, 7],
        vec![2, 6, 0],
    ] {
        assert!(decode_record(&bytes).is_err(), "accepted {bytes:02x?}");
    }
    for st in [10u64, 11] {
        assert_eq!(decode_record(&[2, st as u8]), Err(Error::Corrupt));
    }
    assert_eq!(decode_record(&[2, 0x80]), Err(Error::UnexpectedEof));
    assert_eq!(decode_record(&[2, 0x80, 0]), Err(Error::UnexpectedEof));
    assert_eq!(
        decode_record(&[2, 14, 0xaa]),
        Ok(vec![RecordValue::Blob(vec![0xaa])])
    );
    assert_eq!(
        decode_record(&[2, 15, 0xaa]),
        Ok(vec![RecordValue::Text(vec![0xaa])])
    );

    let valid = encode_record(&[
        RecordValue::Integer(-140_737_488_355_328),
        RecordValue::Real(0x0123_4567_89ab_cdef),
        RecordValue::Blob(vec![0, 1, 2, 3]),
    ])
    .unwrap();
    for end in 0..valid.len() {
        assert!(decode_record(&valid[..end]).is_err(), "prefix {end}");
    }
    let mut trailing = valid;
    trailing.push(0);
    assert_eq!(decode_record(&trailing), Err(Error::Corrupt));
}

#[test]
fn arbitrary_input_does_not_panic() {
    let mut state = 0x4d59_5df4_d0f3_3173u64;
    for len in 0..80usize {
        for _ in 0..64 {
            let mut bytes = Vec::with_capacity(len);
            for _ in 0..len {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                bytes.push(state as u8);
            }
            let _ = decode_record(&bytes);
        }
    }
}
