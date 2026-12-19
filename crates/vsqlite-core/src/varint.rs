//! SQLite3 1–9 byte big-endian varint codec.
//!
//! Per the SQLite3 file format specification:
//! - Bytes 0..=7 carry 7 payload bits in bits 0..=6 and a continuation flag in bit 7.
//! - Byte 8 (the 9th byte), if reached, carries all 8 payload bits (no continuation flag),
//!   allowing full 64-bit unsigned values (`0..=u64::MAX`) to be represented in at most 9 bytes.
//!
//! Written in straight-line, loop-free, panic-free safe Rust for clean Aeneas → Lean 4 translation.

use crate::Error;

/// Decodes a SQLite3 varint (1 to 9 bytes) from the start of `input`.
///
/// Returns `Ok((value, bytes_read))` on success, or `Err(Error::UnexpectedEof)` if `input`
/// ends before a terminating byte is encountered. Never panics on any `&[u8]`.
pub fn decode_varint(input: &[u8]) -> Result<(u64, usize), Error> {
    let len = input.len();
    if len == 0 {
        return Err(Error::UnexpectedEof);
    }

    let b0 = input[0];
    if b0 < 0x80 {
        return Ok((b0 as u64, 1));
    }
    let acc0 = (b0 & 0x7f) as u64;

    if len < 2 {
        return Err(Error::UnexpectedEof);
    }
    let b1 = input[1];
    let acc1 = (acc0 << 7) | ((b1 & 0x7f) as u64);
    if b1 < 0x80 {
        return Ok((acc1, 2));
    }

    if len < 3 {
        return Err(Error::UnexpectedEof);
    }
    let b2 = input[2];
    let acc2 = (acc1 << 7) | ((b2 & 0x7f) as u64);
    if b2 < 0x80 {
        return Ok((acc2, 3));
    }

    if len < 4 {
        return Err(Error::UnexpectedEof);
    }
    let b3 = input[3];
    let acc3 = (acc2 << 7) | ((b3 & 0x7f) as u64);
    if b3 < 0x80 {
        return Ok((acc3, 4));
    }

    if len < 5 {
        return Err(Error::UnexpectedEof);
    }
    let b4 = input[4];
    let acc4 = (acc3 << 7) | ((b4 & 0x7f) as u64);
    if b4 < 0x80 {
        return Ok((acc4, 5));
    }

    if len < 6 {
        return Err(Error::UnexpectedEof);
    }
    let b5 = input[5];
    let acc5 = (acc4 << 7) | ((b5 & 0x7f) as u64);
    if b5 < 0x80 {
        return Ok((acc5, 6));
    }

    if len < 7 {
        return Err(Error::UnexpectedEof);
    }
    let b6 = input[6];
    let acc6 = (acc5 << 7) | ((b6 & 0x7f) as u64);
    if b6 < 0x80 {
        return Ok((acc6, 7));
    }

    if len < 8 {
        return Err(Error::UnexpectedEof);
    }
    let b7 = input[7];
    let acc7 = (acc6 << 7) | ((b7 & 0x7f) as u64);
    if b7 < 0x80 {
        return Ok((acc7, 8));
    }

    if len < 9 {
        return Err(Error::UnexpectedEof);
    }
    let b8 = input[8];
    let acc8 = (acc7 << 8) | (b8 as u64);
    Ok((acc8, 9))
}

/// Encodes `value` into its canonical shortest SQLite3 varint representation (1 to 9 bytes)
/// at the start of `out`, returning the number of bytes written (`1..=9`).
pub fn encode_varint(value: u64, out: &mut [u8; 9]) -> usize {
    if value <= 0x7f {
        out[0] = value as u8;
        1
    } else if value <= 0x3fff {
        out[0] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[1] = (value & 0x7f) as u8;
        2
    } else if value <= 0x1f_ffff {
        out[0] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[2] = (value & 0x7f) as u8;
        3
    } else if value <= 0x0fff_ffff {
        out[0] = (((value >> 21) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[3] = (value & 0x7f) as u8;
        4
    } else if value <= 0x07_ffff_ffff {
        out[0] = (((value >> 28) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 21) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[3] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[4] = (value & 0x7f) as u8;
        5
    } else if value <= 0x03ff_ffff_ffff {
        out[0] = (((value >> 35) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 28) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 21) & 0x7f) as u8) | 0x80;
        out[3] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[4] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[5] = (value & 0x7f) as u8;
        6
    } else if value <= 0x01_ffff_ffff_ffff {
        out[0] = (((value >> 42) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 35) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 28) & 0x7f) as u8) | 0x80;
        out[3] = (((value >> 21) & 0x7f) as u8) | 0x80;
        out[4] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[5] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[6] = (value & 0x7f) as u8;
        7
    } else if value <= 0x00ff_ffff_ffff_ffff {
        out[0] = (((value >> 49) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 42) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 35) & 0x7f) as u8) | 0x80;
        out[3] = (((value >> 28) & 0x7f) as u8) | 0x80;
        out[4] = (((value >> 21) & 0x7f) as u8) | 0x80;
        out[5] = (((value >> 14) & 0x7f) as u8) | 0x80;
        out[6] = (((value >> 7) & 0x7f) as u8) | 0x80;
        out[7] = (value & 0x7f) as u8;
        8
    } else {
        out[0] = (((value >> 57) & 0x7f) as u8) | 0x80;
        out[1] = (((value >> 50) & 0x7f) as u8) | 0x80;
        out[2] = (((value >> 43) & 0x7f) as u8) | 0x80;
        out[3] = (((value >> 36) & 0x7f) as u8) | 0x80;
        out[4] = (((value >> 29) & 0x7f) as u8) | 0x80;
        out[5] = (((value >> 22) & 0x7f) as u8) | 0x80;
        out[6] = (((value >> 15) & 0x7f) as u8) | 0x80;
        out[7] = (((value >> 8) & 0x7f) as u8) | 0x80;
        out[8] = (value & 0xff) as u8;
        9
    }
}
