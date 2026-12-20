//! Lawful SQLite3 key comparators for `rowid` (`i64`) and record keys (`&[RecordValue]`).
//!
//! Implements SQLite3's exact storage-class ordering (`NULL < INT/REAL < TEXT < BLOB`),
//! exact `i64` vs IEEE-754 binary64 `u64` numeric comparison in pure integer arithmetic
//! (no floating-point operations, no NaN partial-order traps), a generic [`Collation`]
//! trait, and the concrete [`BinaryCollation`].

use core::cmp::Ordering;

use crate::record::{decode_record, RecordValue};
use crate::Error;

/// Compares two signed 64-bit SQLite3 table `rowid` keys.
#[inline]
pub fn compare_rowid(a: i64, b: i64) -> Ordering {
    a.cmp(&b)
}

/// Lexicographical byte-slice comparison (equivalent to C `memcmp` / SQLite `BINARY`).
pub fn compare_bytes_lex(a: &[u8], b: &[u8]) -> Ordering {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0usize;
    while i < min_len {
        let ba = a[i];
        let bb = b[i];
        if ba < bb {
            return Ordering::Less;
        }
        if ba > bb {
            return Ordering::Greater;
        }
        i += 1;
    }
    a.len().cmp(&b.len())
}

/// Lawful text collation used when comparing `RecordValue::Text` values in index records.
///
/// Implementors must define a total preorder (`refl`, `symm`, `trans`) on byte slices.
pub trait Collation {
    /// Compares two raw SQLite3 text byte slices.
    fn compare_text(&self, a: &[u8], b: &[u8]) -> Ordering;
}

/// SQLite3 built-in `BINARY` collation (lexicographical unsigned byte comparison).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BinaryCollation;

impl Collation for BinaryCollation {
    #[inline]
    fn compare_text(&self, a: &[u8], b: &[u8]) -> Ordering {
        compare_bytes_lex(a, b)
    }
}

/// Returns `true` iff `bits` encodes an IEEE-754 binary64 NaN (`exp == 0x7ff && frac != 0`).
#[inline]
pub fn is_ieee_nan(bits: u64) -> bool {
    let exp = (bits >> 52) & 0x7ff;
    let frac = bits & 0x000f_ffff_ffff_ffff;
    exp == 0x7ff && frac != 0
}

/// Returns the SQLite3 storage-class rank of a [`RecordValue`]:
/// - `0`: `Null` (and IEEE-754 NaN, which SQLite3 treats as `NULL`)
/// - `1`: `Integer` or non-NaN `Real`
/// - `2`: `Text`
/// - `3`: `Blob`
#[inline]
pub fn storage_class_rank(v: &RecordValue) -> u8 {
    match v {
        RecordValue::Null => 0,
        RecordValue::Integer(_) => 1,
        RecordValue::Real(bits) => {
            if is_ieee_nan(*bits) {
                0
            } else {
                1
            }
        }
        RecordValue::Text(_) => 2,
        RecordValue::Blob(_) => 3,
    }
}

/// Converts a non-NaN IEEE-754 binary64 bit pattern into a `u64` whose unsigned
/// order matches the exact IEEE-754 numeric order (with `-0.0` normalized to `+0.0`).
#[inline]
fn sortable_real_key(bits: u64) -> u64 {
    let norm = if bits == 0x8000_0000_0000_0000 {
        0u64
    } else {
        bits
    };
    if (norm >> 63) != 0 {
        !norm
    } else {
        norm ^ 0x8000_0000_0000_0000
    }
}

/// Compares two non-NaN IEEE-754 binary64 values represented by their raw bit patterns.
#[inline]
pub fn compare_non_nan_reals(a: u64, b: u64) -> Ordering {
    sortable_real_key(a).cmp(&sortable_real_key(b))
}

/// Exact comparison between a signed 64-bit integer `i` and a non-NaN IEEE-754 binary64
/// `bits`, using pure integer arithmetic (matching SQLite3's `sqlite3IntFloatCompare`).
pub fn compare_int_real(i: i64, bits: u64) -> Ordering {
    let sign = (bits >> 63) != 0;
    let exp = ((bits >> 52) & 0x7ff) as u32;
    let frac = bits & 0x000f_ffff_ffff_ffff;

    // ±Infinity (caller guarantees non-NaN, so frac == 0).
    if exp == 0x7ff {
        return if sign {
            Ordering::Greater // i > -inf
        } else {
            Ordering::Less // i < +inf
        };
    }

    // ±0.0
    if exp == 0 && frac == 0 {
        return i.cmp(&0);
    }

    // Opposite signs or i == 0.
    if sign {
        // Real is strictly negative.
        if i >= 0 {
            return Ordering::Greater;
        }
    } else {
        // Real is strictly positive.
        if i <= 0 {
            return Ordering::Less;
        }
    }

    // Both `i` and `bits` are strictly non-zero and have the same sign.
    // Compare their positive magnitudes `abs_i` and `|f| = mantissa * 2^e`.
    let abs_i: u64 = i.unsigned_abs();
    let (mantissa, e): (u64, i32) = if exp == 0 {
        // Subnormal: frac * 2^-1074
        (frac, -1074)
    } else {
        // Normal: (2^52 + frac) * 2^(exp - 1075)
        ((1u64 << 52) | frac, (exp as i32) - 1075)
    };

    let mag_ord = if e >= 0 {
        if e >= 12 {
            // mantissa >= 2^52, so mantissa * 2^e >= 2^64 > 2^63 >= abs_i.
            Ordering::Less
        } else {
            let f_scaled = (mantissa as u128) << (e as u32);
            (abs_i as u128).cmp(&f_scaled)
        }
    } else {
        let shift = (-e) as u32;
        if shift >= 64 {
            // mantissa < 2^53, so mantissa / 2^shift < 2^-11 < 1 <= abs_i.
            Ordering::Greater
        } else {
            // abs_i <= 2^63 and shift <= 63 => (abs_i << shift) <= 2^126 < 2^128.
            let i_scaled = (abs_i as u128) << shift;
            i_scaled.cmp(&(mantissa as u128))
        }
    };

    if sign {
        mag_ord.reverse()
    } else {
        mag_ord
    }
}

/// Compares two SQLite3 [`RecordValue`]s under SQLite3 storage-class rules and `collation`.
pub fn compare_value<C: Collation>(a: &RecordValue, b: &RecordValue, collation: &C) -> Ordering {
    let ra = storage_class_rank(a);
    let rb = storage_class_rank(b);
    if ra != rb {
        return ra.cmp(&rb);
    }

    match (a, b) {
        (RecordValue::Null, RecordValue::Null) => Ordering::Equal,
        (RecordValue::Null, RecordValue::Real(_)) | (RecordValue::Real(_), RecordValue::Null) => {
            // Both have rank 0 (NaN treated as NULL).
            Ordering::Equal
        }
        (RecordValue::Integer(ia), RecordValue::Integer(ib)) => ia.cmp(ib),
        (RecordValue::Integer(ia), RecordValue::Real(rb_bits)) => compare_int_real(*ia, *rb_bits),
        (RecordValue::Real(ra_bits), RecordValue::Integer(ib)) => {
            compare_int_real(*ib, *ra_bits).reverse()
        }
        (RecordValue::Real(ra_bits), RecordValue::Real(rb_bits)) => {
            if ra == 0 {
                // Both NaN (rank 0).
                Ordering::Equal
            } else {
                compare_non_nan_reals(*ra_bits, *rb_bits)
            }
        }
        (RecordValue::Text(ta), RecordValue::Text(tb)) => {
            collation.compare_text(ta.as_slice(), tb.as_slice())
        }
        (RecordValue::Blob(ba), RecordValue::Blob(bb)) => {
            compare_bytes_lex(ba.as_slice(), bb.as_slice())
        }
        _ => Ordering::Equal,
    }
}

/// Compares two SQLite3 record keys column-by-column using `collation`.
pub fn compare_record<C: Collation>(
    a: &[RecordValue],
    b: &[RecordValue],
    collation: &C,
) -> Ordering {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0usize;
    while i < min_len {
        let ord = compare_value(&a[i], &b[i], collation);
        if ord != Ordering::Equal {
            return ord;
        }
        i += 1;
    }
    a.len().cmp(&b.len())
}

/// Compares two SQLite3 record keys using [`BinaryCollation`].
#[inline]
pub fn compare_record_binary(a: &[RecordValue], b: &[RecordValue]) -> Ordering {
    compare_record(a, b, &BinaryCollation)
}

/// Decodes and compares two raw SQLite3 record byte slices using `collation`.
pub fn compare_record_bytes<C: Collation>(
    a: &[u8],
    b: &[u8],
    collation: &C,
) -> Result<Ordering, Error> {
    let ra = decode_record(a)?;
    let rb = decode_record(b)?;
    Ok(compare_record(&ra, &rb, collation))
}

/// Decodes and compares two raw SQLite3 record byte slices using [`BinaryCollation`].
#[inline]
pub fn compare_record_bytes_binary(a: &[u8], b: &[u8]) -> Result<Ordering, Error> {
    compare_record_bytes(a, b, &BinaryCollation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn rowid_ordering_extremes() {
        assert_eq!(compare_rowid(i64::MIN, i64::MAX), Ordering::Less);
        assert_eq!(compare_rowid(i64::MIN, -1), Ordering::Less);
        assert_eq!(compare_rowid(-1, 0), Ordering::Less);
        assert_eq!(compare_rowid(0, 1), Ordering::Less);
        assert_eq!(compare_rowid(42, 42), Ordering::Equal);
        assert_eq!(compare_rowid(i64::MAX, i64::MIN), Ordering::Greater);
    }

    #[test]
    fn storage_class_order_and_numeric_equality() {
        let vals = vec![
            RecordValue::Null,
            RecordValue::Real(f64::NEG_INFINITY.to_bits()),
            RecordValue::Integer(i64::MIN),
            RecordValue::Real((-1.5f64).to_bits()),
            RecordValue::Integer(-1),
            RecordValue::Real((-0.5f64).to_bits()),
            RecordValue::Integer(0),
            RecordValue::Real(0.5f64.to_bits()),
            RecordValue::Integer(1),
            RecordValue::Real(1.5f64.to_bits()),
            RecordValue::Integer(i64::MAX),
            RecordValue::Real(9_223_372_036_854_775_808.0f64.to_bits()), // 2^63 > i64::MAX
            RecordValue::Real(f64::INFINITY.to_bits()),
            RecordValue::Text(vec![]),
            RecordValue::Text(b"a".to_vec()),
            RecordValue::Text(b"ab".to_vec()),
            RecordValue::Text(b"b".to_vec()),
            RecordValue::Blob(vec![]),
            RecordValue::Blob(vec![0x00]),
            RecordValue::Blob(vec![0x00, 0x01]),
            RecordValue::Blob(vec![0xff]),
        ];

        for i in 0..vals.len() {
            assert_eq!(
                compare_value(&vals[i], &vals[i], &BinaryCollation),
                Ordering::Equal
            );
            for j in (i + 1)..vals.len() {
                assert_eq!(
                    compare_value(&vals[i], &vals[j], &BinaryCollation),
                    Ordering::Less,
                    "expected vals[{i}] < vals[{j}]"
                );
                assert_eq!(
                    compare_value(&vals[j], &vals[i], &BinaryCollation),
                    Ordering::Greater,
                    "expected vals[{j}] > vals[{i}]"
                );
            }
        }
    }

    #[test]
    fn int_real_precision_boundaries() {
        // 2^53 = 9007199254740992 is exact in f64; 2^53 + 1 is NOT exact in f64.
        let p53: i64 = 1i64 << 53;
        let p53_f = (p53 as f64).to_bits();
        assert_eq!(compare_int_real(p53, p53_f), Ordering::Equal);
        assert_eq!(compare_int_real(p53 + 1, p53_f), Ordering::Greater);
        assert_eq!(compare_int_real(p53 - 1, p53_f), Ordering::Less);

        // -2^63 == -9223372036854775808.0 exactly in f64!
        let min_f = (-9223372036854775808.0f64).to_bits();
        assert_eq!(compare_int_real(i64::MIN, min_f), Ordering::Equal);
        assert_eq!(compare_int_real(i64::MIN + 1, min_f), Ordering::Greater);

        // +0.0 == -0.0 == 0
        assert_eq!(compare_int_real(0, 0.0f64.to_bits()), Ordering::Equal);
        assert_eq!(compare_int_real(0, (-0.0f64).to_bits()), Ordering::Equal);
        assert_eq!(
            compare_non_nan_reals(0.0f64.to_bits(), (-0.0f64).to_bits()),
            Ordering::Equal
        );

        // Subnormal > 0 and < 1
        let min_subnormal = 1u64;
        assert_eq!(compare_int_real(0, min_subnormal), Ordering::Less);
        assert_eq!(compare_int_real(1, min_subnormal), Ordering::Greater);
        assert_eq!(
            compare_int_real(-1, min_subnormal | (1u64 << 63)),
            Ordering::Less
        );
        assert_eq!(
            compare_int_real(0, min_subnormal | (1u64 << 63)),
            Ordering::Greater
        );
    }

    #[test]
    fn record_comparison_lexicographic_with_prefix() {
        let a = vec![RecordValue::Text(b"alpha".to_vec()), RecordValue::Integer(1)];
        let b = vec![RecordValue::Text(b"alpha".to_vec()), RecordValue::Integer(2)];
        let p = vec![RecordValue::Text(b"alpha".to_vec())];
        assert_eq!(compare_record_binary(&p, &a), Ordering::Less);
        assert_eq!(compare_record_binary(&a, &b), Ordering::Less);
        assert_eq!(compare_record_binary(&b, &a), Ordering::Greater);
    }
}
