//! SQLite3 record serial types, values, and complete record payload codec.
//!
//! `Real` stores the exact IEEE 754 binary64 bit pattern. This keeps the verified
//! storage core independent of floating-point operations while preserving every
//! SQLite3 `REAL` encoding, including signed zeroes, infinities, and NaNs.

extern crate alloc;

use alloc::vec::Vec;

use crate::Error;
use crate::varint::{decode_varint, encode_varint};

/// One value in a SQLite3 record. `Text` contains the database text encoding's
/// bytes; this module does not reinterpret them as host strings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordValue {
    /// SQL `NULL` (serial type 0).
    Null,
    /// A signed SQL integer (canonical serial types 8, 9, or 1 through 6).
    Integer(i64),
    /// The exact bits of an IEEE 754 binary64 SQL `REAL` (serial type 7).
    Real(u64),
    /// Bytes of a SQL `BLOB` (even serial types at least 12).
    Blob(Vec<u8>),
    /// Bytes of a SQL `TEXT` value (odd serial types at least 13).
    Text(Vec<u8>),
}

/// Returns the exact content byte length of a SQLite3 serial type.
/// Serial types 10 and 11 are reserved for internal SQLite use and are rejected.
pub fn serial_type_content_size(st: u64) -> Result<usize, Error> {
    if st == 0 || st == 8 || st == 9 {
        Ok(0)
    } else if st == 1 {
        Ok(1)
    } else if st == 2 {
        Ok(2)
    } else if st == 3 {
        Ok(3)
    } else if st == 4 {
        Ok(4)
    } else if st == 5 {
        Ok(6)
    } else if st == 6 || st == 7 {
        Ok(8)
    } else if st == 10 || st == 11 {
        Err(Error::Corrupt)
    } else {
        let base = if st & 1 == 0 { 12 } else { 13 };
        let n = (st - base) / 2;
        if n > usize::MAX as u64 {
            Err(Error::Corrupt)
        } else {
            Ok(n as usize)
        }
    }
}

/// Returns the minimal SQLite3 serial type for a signed integer.
#[allow(clippy::manual_range_contains)]
pub fn integer_serial_type(value: i64) -> u64 {
    if value == 0 {
        8
    } else if value == 1 {
        9
    } else if value >= -128 && value <= 127 {
        1
    } else if value >= -32768 && value <= 32767 {
        2
    } else if value >= -8_388_608 && value <= 8_388_607 {
        3
    } else if value >= -2_147_483_648 && value <= 2_147_483_647 {
        4
    } else if value >= -140_737_488_355_328 && value <= 140_737_488_355_327 {
        5
    } else {
        6
    }
}

fn read_be_u64(input: &[u8]) -> u64 {
    u64::from_be_bytes([
        input[0], input[1], input[2], input[3], input[4], input[5], input[6], input[7],
    ])
}

fn read_be_signed(input: &[u8], st: u64) -> i64 {
    match st {
        1 => input[0] as i8 as i64,
        2 => i16::from_be_bytes([input[0], input[1]]) as i64,
        3 => {
            let bits = ((input[0] as u32) << 16) | ((input[1] as u32) << 8) | input[2] as u32;
            (((bits << 8) as i32) >> 8) as i64
        }
        4 => i32::from_be_bytes([input[0], input[1], input[2], input[3]]) as i64,
        5 => {
            let bits = ((input[0] as u64) << 40)
                | ((input[1] as u64) << 32)
                | ((input[2] as u64) << 24)
                | ((input[3] as u64) << 16)
                | ((input[4] as u64) << 8)
                | input[5] as u64;
            ((bits << 16) as i64) >> 16
        }
        _ => i64::from_be_bytes([
            input[0], input[1], input[2], input[3], input[4], input[5], input[6], input[7],
        ]),
    }
}

fn decode_value(st: u64, input: &[u8], offset: usize) -> Result<(RecordValue, usize), Error> {
    match serial_type_content_size(st) {
        Err(e) => Err(e),
        Ok(size) => {
            if offset > input.len() || size > input.len() - offset {
                Err(Error::UnexpectedEof)
            } else {
                let end = offset + size;
                let content = &input[offset..end];
                match st {
                    0 => Ok((RecordValue::Null, end)),
                    1..=6 => Ok((RecordValue::Integer(read_be_signed(content, st)), end)),
                    7 => Ok((RecordValue::Real(read_be_u64(content)), end)),
                    8 => Ok((RecordValue::Integer(0), end)),
                    9 => Ok((RecordValue::Integer(1), end)),
                    _ if st & 1 == 0 => Ok((RecordValue::Blob(content.to_vec()), end)),
                    _ => Ok((RecordValue::Text(content.to_vec()), end)),
                }
            }
        }
    }
}

fn decode_values(
    input: &[u8],
    header_offset: usize,
    header_end: usize,
    payload_offset: usize,
    mut values: Vec<RecordValue>,
) -> Result<Vec<RecordValue>, Error> {
    if header_offset == header_end {
        if payload_offset == input.len() {
            Ok(values)
        } else {
            Err(Error::Corrupt)
        }
    } else {
        match decode_varint(&input[header_offset..header_end]) {
            Err(e) => Err(e),
            Ok((st, st_len)) => {
                if st_len > header_end - header_offset {
                    Err(Error::Corrupt)
                } else {
                    let next_header = header_offset + st_len;
                    match decode_value(st, input, payload_offset) {
                        Err(e) => Err(e),
                        Ok((value, next_payload)) => {
                            values.push(value);
                            decode_values(input, next_header, header_end, next_payload, values)
                        }
                    }
                }
            }
        }
    }
}

/// Decodes exactly one complete SQLite3 record payload.
///
/// The header-size varint includes its own bytes and must be canonical. Every
/// serial-type varint must fit within the declared header, and the body must end
/// exactly with the input. Non-canonical varints, reserved serial types, zero or
/// undersized headers, truncation, and trailing bytes return an error.
pub fn decode_record(input: &[u8]) -> Result<Vec<RecordValue>, Error> {
    match decode_varint(input) {
        Err(e) => Err(e),
        Ok((header_size_u64, size_len)) => {
            let mut canonical = [0u8; 9];
            let canonical_len = encode_varint(header_size_u64, &mut canonical);
            if canonical_len != size_len
                || header_size_u64 < size_len as u64
                || header_size_u64 > input.len() as u64
            {
                Err(Error::Corrupt)
            } else {
                decode_values(
                    input,
                    size_len,
                    header_size_u64 as usize,
                    header_size_u64 as usize,
                    Vec::new(),
                )
            }
        }
    }
}

fn value_serial_type(value: &RecordValue) -> Result<u64, Error> {
    match value {
        RecordValue::Null => Ok(0),
        RecordValue::Integer(v) => Ok(integer_serial_type(*v)),
        RecordValue::Real(_) => Ok(7),
        RecordValue::Blob(bytes) | RecordValue::Text(bytes) => {
            let len = bytes.len() as u64;
            if len > (u64::MAX - 13) / 2 {
                Err(Error::Corrupt)
            } else {
                let base = match value {
                    RecordValue::Blob(_) => 12,
                    _ => 13,
                };
                Ok(base + len * 2)
            }
        }
    }
}

fn serial_types_len(values: &[RecordValue]) -> Result<(usize, usize), Error> {
    if values.is_empty() {
        Ok((0, 0))
    } else {
        let st = value_serial_type(&values[0])?;
        let (header_len, payload_len) = serial_types_len(&values[1..])?;
        let mut st_buf = [0u8; 9];
        let st_len = encode_varint(st, &mut st_buf);
        let content_len = serial_type_content_size(st)?;
        match (
            header_len.checked_add(st_len),
            payload_len.checked_add(content_len),
        ) {
            (Some(h), Some(p)) => Ok((h, p)),
            _ => Err(Error::Corrupt),
        }
    }
}

fn push_varint(out: &mut Vec<u8>, value: u64) {
    let mut encoded = [0u8; 9];
    let size = encode_varint(value, &mut encoded);
    out.extend_from_slice(&encoded[..size]);
}

fn encode_serial_types(values: &[RecordValue], out: &mut Vec<u8>) -> Result<(), Error> {
    if values.is_empty() {
        Ok(())
    } else {
        let st = value_serial_type(&values[0])?;
        push_varint(out, st);
        encode_serial_types(&values[1..], out)
    }
}

fn encode_integer(out: &mut Vec<u8>, value: i64, st: u64) {
    match st {
        1 => out.push(value as u8),
        2 => out.extend_from_slice(&(value as i16).to_be_bytes()),
        3 => out.extend_from_slice(&value.to_be_bytes()[5..]),
        4 => out.extend_from_slice(&(value as i32).to_be_bytes()),
        5 => out.extend_from_slice(&value.to_be_bytes()[2..]),
        6 => out.extend_from_slice(&value.to_be_bytes()),
        _ => {}
    }
}

fn encode_values(values: &[RecordValue], out: &mut Vec<u8>) -> Result<(), Error> {
    if values.is_empty() {
        Ok(())
    } else {
        match &values[0] {
            RecordValue::Null => {}
            RecordValue::Integer(v) => encode_integer(out, *v, integer_serial_type(*v)),
            RecordValue::Real(bits) => out.extend_from_slice(&bits.to_be_bytes()),
            RecordValue::Blob(bytes) | RecordValue::Text(bytes) => out.extend_from_slice(bytes),
        }
        encode_values(&values[1..], out)
    }
}

/// Encodes values as a canonical SQLite3 record payload, choosing the smallest
/// integer representation and shortest varints. Returns `Error::Corrupt` if a
/// length cannot be represented by this platform or by SQLite's `u64` serial types.
fn record_header_size(serial_len: usize) -> Result<usize, Error> {
    let s = serial_len as u64;
    let size_len: usize = if s <= 0x7e {
        1
    } else if s <= 0x3ffd {
        2
    } else if s <= 0x1f_fffc {
        3
    } else if s <= 0x0fff_fffb {
        4
    } else if s <= 0x07_ffff_fffa {
        5
    } else if s <= 0x03ff_ffff_fff9 {
        6
    } else if s <= 0x01_ffff_ffff_fff8 {
        7
    } else if s <= 0x00ff_ffff_ffff_fff7 {
        8
    } else {
        9
    };
    serial_len.checked_add(size_len).ok_or(Error::Corrupt)
}

pub fn encode_record(values: &[RecordValue]) -> Result<Vec<u8>, Error> {
    let (serial_len, payload_len) = serial_types_len(values)?;
    let header_size = record_header_size(serial_len)?;
    let total_len = header_size.checked_add(payload_len).ok_or(Error::Corrupt)?;
    let mut out = Vec::with_capacity(total_len);
    push_varint(&mut out, header_size as u64);
    encode_serial_types(values, &mut out)?;
    encode_values(values, &mut out)?;
    Ok(out)
}
