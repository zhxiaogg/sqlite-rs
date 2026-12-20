//! SQLite3 dynamic values, type affinity, 3-valued logic (`TriBool`), and total
//! storage-class comparison reusing `vsqlite-core`'s verified `compare_int_real`.

use std::cmp::Ordering;
use std::fmt;

use vsqlite_core::btree::key::{
    compare_bytes_lex, compare_int_real, compare_non_nan_reals, is_ieee_nan,
};
use vsqlite_core::RecordValue;

use crate::SqlError;

/// SQLite3 dynamic runtime value.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Integer(i64),
    Real(f64),
    Text(String),
    Blob(Vec<u8>),
}

impl Value {
    /// Constructs a `Value::Real`, normalizing IEEE-754 `NaN` to `Value::Null`
    /// as SQLite does.
    pub fn from_f64(v: f64) -> Self {
        if v.is_nan() {
            Value::Null
        } else {
            Value::Real(v)
        }
    }

    /// Returns `true` if this value is `Value::Null` (or a `NaN` real).
    #[inline]
    pub fn is_null(&self) -> bool {
        match self {
            Value::Null => true,
            Value::Real(f) => is_ieee_nan(f.to_bits()),
            _ => false,
        }
    }

    /// Returns the SQLite3 storage-class rank:
    /// - `0`: `Null` (and IEEE-754 `NaN`)
    /// - `1`: `Integer` or non-NaN `Real`
    /// - `2`: `Text`
    /// - `3`: `Blob`
    #[inline]
    pub fn storage_class_rank(&self) -> u8 {
        match self {
            Value::Null => 0,
            Value::Integer(_) => 1,
            Value::Real(f) => {
                if is_ieee_nan(f.to_bits()) {
                    0
                } else {
                    1
                }
            }
            Value::Text(_) => 2,
            Value::Blob(_) => 3,
        }
    }

    /// Converts this dynamic SQL value into a `vsqlite_core::RecordValue`.
    /// IEEE-754 `NaN` is normalized to `RecordValue::Null`.
    pub fn to_record_value(&self) -> RecordValue {
        match self {
            Value::Null => RecordValue::Null,
            Value::Integer(i) => RecordValue::Integer(*i),
            Value::Real(f) => {
                let bits = f.to_bits();
                if is_ieee_nan(bits) {
                    RecordValue::Null
                } else {
                    RecordValue::Real(bits)
                }
            }
            Value::Text(s) => RecordValue::Text(s.as_bytes().to_vec()),
            Value::Blob(b) => RecordValue::Blob(b.clone()),
        }
    }

    /// Converts a `vsqlite_core::RecordValue` into a dynamic `Value`.
    /// Returns `Err(SqlError::Corrupt)` if a `RecordValue::Text` is not valid UTF-8.
    pub fn from_record_value(rv: &RecordValue) -> Result<Self, SqlError> {
        match rv {
            RecordValue::Null => Ok(Value::Null),
            RecordValue::Integer(i) => Ok(Value::Integer(*i)),
            RecordValue::Real(bits) => {
                if is_ieee_nan(*bits) {
                    Ok(Value::Null)
                } else {
                    Ok(Value::Real(f64::from_bits(*bits)))
                }
            }
            RecordValue::Text(bytes) => {
                let s = std::str::from_utf8(bytes)
                    .map_err(|_| SqlError::Corrupt("invalid UTF-8 in TEXT record value".into()))?;
                Ok(Value::Text(s.to_owned()))
            }
            RecordValue::Blob(b) => Ok(Value::Blob(b.clone())),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Null => write!(f, "NULL"),
            Value::Integer(i) => write!(f, "{i}"),
            Value::Real(r) => write!(f, "{r}"),
            Value::Text(s) => write!(f, "{s}"),
            Value::Blob(b) => {
                write!(f, "X'")?;
                for byte in b {
                    write!(f, "{byte:02X}")?;
                }
                write!(f, "'")
            }
        }
    }
}

/// Total SQLite3 storage-class comparison (`NULL < INT/REAL < TEXT < BLOB`).
///
/// Reuses `vsqlite_core::btree::key::{compare_int_real, compare_non_nan_reals,
/// compare_bytes_lex}` so SQL-level ordering agrees bit-for-bit with B-tree key
/// ordering and forms a lawful total preorder (with `NaN` treated as `NULL` and
/// `-0.0 == +0.0 == 0`).
pub fn compare_value(a: &Value, b: &Value) -> Ordering {
    let ra = a.storage_class_rank();
    let rb = b.storage_class_rank();
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (Value::Null, Value::Null) => Ordering::Equal,
        (Value::Null, Value::Real(_)) | (Value::Real(_), Value::Null) => Ordering::Equal,
        (Value::Integer(ia), Value::Integer(ib)) => ia.cmp(ib),
        (Value::Integer(ia), Value::Real(fb)) => compare_int_real(*ia, fb.to_bits()),
        (Value::Real(fa), Value::Integer(ib)) => compare_int_real(*ib, fa.to_bits()).reverse(),
        (Value::Real(fa), Value::Real(fb)) => {
            let ba = fa.to_bits();
            let bb = fb.to_bits();
            if is_ieee_nan(ba) && is_ieee_nan(bb) {
                Ordering::Equal
            } else {
                compare_non_nan_reals(ba, bb)
            }
        }
        (Value::Text(sa), Value::Text(sb)) => compare_bytes_lex(sa.as_bytes(), sb.as_bytes()),
        (Value::Blob(ba), Value::Blob(bb)) => compare_bytes_lex(ba, bb),
        _ => Ordering::Equal,
    }
}

/// SQLite3 column type affinity (Section 3.1 of SQLite Datatypes documentation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Affinity {
    Integer,
    Text,
    Blob,
    Real,
    Numeric,
}

impl Affinity {
    /// Determines SQLite3 column affinity from a declared column type name using
    /// SQLite's exact 5-rule order:
    /// 1. Contains `"INT"` -> `Integer`
    /// 2. Contains `"CHAR"`, `"CLOB"`, or `"TEXT"` -> `Text`
    /// 3. Contains `"BLOB"` or is empty -> `Blob`
    /// 4. Contains `"REAL"`, `"FLOA"`, or `"DOUB"` -> `Real`
    /// 5. Otherwise -> `Numeric`
    pub fn from_type_name(type_name: &str) -> Self {
        let upper = type_name.trim().to_ascii_uppercase();
        if upper.is_empty() {
            return Affinity::Blob;
        }
        if upper.contains("INT") {
            Affinity::Integer
        } else if upper.contains("CHAR") || upper.contains("CLOB") || upper.contains("TEXT") {
            Affinity::Text
        } else if upper.contains("BLOB") {
            Affinity::Blob
        } else if upper.contains("REAL") || upper.contains("FLOA") || upper.contains("DOUB") {
            Affinity::Real
        } else {
            Affinity::Numeric
        }
    }

    /// Applies SQLite3 type affinity coercion to a `Value`.
    pub fn apply(self, value: Value) -> Value {
        match self {
            Affinity::Blob => value,
            Affinity::Text => match value {
                Value::Null | Value::Text(_) | Value::Blob(_) => value,
                Value::Integer(i) => Value::Text(i.to_string()),
                Value::Real(r) => {
                    if is_ieee_nan(r.to_bits()) {
                        Value::Null
                    } else if r.fract() == 0.0 && r.is_finite() && r.abs() < 1e15 {
                        Value::Text(format!("{r:.1}"))
                    } else {
                        Value::Text(format!("{r}"))
                    }
                }
            },
            Affinity::Numeric | Affinity::Integer => match value {
                Value::Null | Value::Integer(_) | Value::Blob(_) => value,
                Value::Real(r) => {
                    if is_ieee_nan(r.to_bits()) {
                        return Value::Null;
                    }
                    if let Some(i) = exact_f64_to_i64(r) {
                        Value::Integer(i)
                    } else {
                        Value::Real(r)
                    }
                }
                Value::Text(ref s) => {
                    let trimmed = s.trim();
                    if let Ok(i) = trimmed.parse::<i64>() {
                        return Value::Integer(i);
                    }
                    if let Ok(r) = trimmed.parse::<f64>() {
                        if r.is_finite() {
                            if let Some(i) = exact_f64_to_i64(r) {
                                return Value::Integer(i);
                            }
                            return Value::Real(r);
                        }
                    }
                    value
                }
            },
            Affinity::Real => match value {
                Value::Null | Value::Blob(_) => value,
                Value::Integer(i) => Value::Real(i as f64),
                Value::Real(r) => {
                    if is_ieee_nan(r.to_bits()) {
                        Value::Null
                    } else {
                        Value::Real(r)
                    }
                }
                Value::Text(ref s) => {
                    let trimmed = s.trim();
                    if let Ok(r) = trimmed.parse::<f64>() {
                        if r.is_finite() {
                            return Value::Real(r);
                        }
                    }
                    value
                }
            },
        }
    }
}

/// Converts a finite `f64` to `i64` iff it has no fractional part and round-trips
/// losslessly within the `i64` range.
fn exact_f64_to_i64(r: f64) -> Option<i64> {
    if !r.is_finite() || r.fract() != 0.0 {
        return None;
    }
    // `i64::MIN as f64` is exact (-2^63); `i64::MAX as f64` rounds up to 2^63.
    const MIN_F: f64 = -9223372036854775808.0; // -2^63
    const MAX_EXCL_F: f64 = 9223372036854775808.0; // +2^63
    if !(MIN_F..MAX_EXCL_F).contains(&r) {
        return None;
    }
    let i = r as i64;
    if (i as f64) == r {
        Some(i)
    } else {
        None
    }
}

/// Kleene 3-valued SQL logic (`TRUE`, `FALSE`, `UNKNOWN` / `NULL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TriBool {
    True,
    False,
    Unknown,
}

impl TriBool {
    /// Lifts a classical `bool` into `TriBool`.
    #[inline]
    pub const fn from_bool(b: bool) -> Self {
        if b {
            TriBool::True
        } else {
            TriBool::False
        }
    }

    /// Returns `true` iff `self == TriBool::True` (used by `WHERE` / `HAVING` filters).
    #[inline]
    pub const fn is_true(self) -> bool {
        matches!(self, TriBool::True)
    }

    /// Kleene 3-valued logical `NOT`.
    #[inline]
    pub const fn not(self) -> Self {
        match self {
            TriBool::True => TriBool::False,
            TriBool::False => TriBool::True,
            TriBool::Unknown => TriBool::Unknown,
        }
    }

    /// Kleene 3-valued logical `AND`.
    #[inline]
    pub const fn and(self, other: Self) -> Self {
        match (self, other) {
            (TriBool::False, _) | (_, TriBool::False) => TriBool::False,
            (TriBool::True, TriBool::True) => TriBool::True,
            _ => TriBool::Unknown,
        }
    }

    /// Kleene 3-valued logical `OR`.
    #[inline]
    pub const fn or(self, other: Self) -> Self {
        match (self, other) {
            (TriBool::True, _) | (_, TriBool::True) => TriBool::True,
            (TriBool::False, TriBool::False) => TriBool::False,
            _ => TriBool::Unknown,
        }
    }

    /// Converts a `TriBool` to its SQLite `Value` representation (`1`, `0`, `NULL`).
    #[inline]
    pub const fn to_value(self) -> Value {
        match self {
            TriBool::True => Value::Integer(1),
            TriBool::False => Value::Integer(0),
            TriBool::Unknown => Value::Null,
        }
    }

    /// Evaluates SQLite truthiness of a runtime `Value`.
    pub fn from_value(v: &Value) -> Self {
        match v {
            Value::Null => TriBool::Unknown,
            Value::Integer(i) => TriBool::from_bool(*i != 0),
            Value::Real(r) => {
                if is_ieee_nan(r.to_bits()) {
                    TriBool::Unknown
                } else {
                    TriBool::from_bool(*r != 0.0)
                }
            }
            Value::Text(s) => {
                let n = parse_leading_number(s);
                TriBool::from_bool(n != 0.0)
            }
            Value::Blob(_) => TriBool::False,
        }
    }
}

/// Parses a leading numeric prefix from a SQLite string for boolean evaluation.
fn parse_leading_number(s: &str) -> f64 {
    let trimmed = s.trim_start();
    if trimmed.is_empty() {
        return 0.0;
    }
    let bytes = trimmed.as_bytes();
    let mut end = 0usize;
    if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
        end += 1;
    }
    let mut has_digits = false;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        has_digits = true;
        end += 1;
    }
    if end < bytes.len() && bytes[end] == b'.' {
        end += 1;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            has_digits = true;
            end += 1;
        }
    }
    if !has_digits {
        return 0.0;
    }
    if end < bytes.len() && (bytes[end] == b'e' || bytes[end] == b'E') {
        let exp_start = end;
        end += 1;
        if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
            end += 1;
        }
        let digit_start = end;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            end += 1;
        }
        if end == digit_start {
            end = exp_start;
        }
    }
    trimmed[..end].parse::<f64>().unwrap_or(0.0)
}

/// SQL 3-valued `a = b` (returns `Unknown` if either operand is `NULL`).
pub fn sql_eq(a: &Value, b: &Value) -> TriBool {
    if a.is_null() || b.is_null() {
        return TriBool::Unknown;
    }
    TriBool::from_bool(compare_value(a, b) == Ordering::Equal)
}

/// SQL 3-valued `a <> b` / `a != b`.
pub fn sql_ne(a: &Value, b: &Value) -> TriBool {
    sql_eq(a, b).not()
}

/// SQL 3-valued `a < b`.
pub fn sql_lt(a: &Value, b: &Value) -> TriBool {
    if a.is_null() || b.is_null() {
        return TriBool::Unknown;
    }
    TriBool::from_bool(compare_value(a, b) == Ordering::Less)
}

/// SQL 3-valued `a <= b`.
pub fn sql_le(a: &Value, b: &Value) -> TriBool {
    if a.is_null() || b.is_null() {
        return TriBool::Unknown;
    }
    TriBool::from_bool(compare_value(a, b) != Ordering::Greater)
}

/// SQL 3-valued `a > b`.
pub fn sql_gt(a: &Value, b: &Value) -> TriBool {
    if a.is_null() || b.is_null() {
        return TriBool::Unknown;
    }
    TriBool::from_bool(compare_value(a, b) == Ordering::Greater)
}

/// SQL 3-valued `a >= b`.
pub fn sql_ge(a: &Value, b: &Value) -> TriBool {
    if a.is_null() || b.is_null() {
        return TriBool::Unknown;
    }
    TriBool::from_bool(compare_value(a, b) != Ordering::Less)
}

/// SQL `a IS b` (null-safe equality: `NULL IS NULL` is `True`).
pub fn sql_is(a: &Value, b: &Value) -> TriBool {
    TriBool::from_bool(compare_value(a, b) == Ordering::Equal)
}

/// SQL `a IS NOT b`.
pub fn sql_is_not(a: &Value, b: &Value) -> TriBool {
    sql_is(a, b).not()
}

/// Canonical hashable key representing a [`Value`] under SQLite3 `IS` / `GROUP BY` /
/// `DISTINCT` equality semantics (`NULL == NULL`, `-0.0 == 0.0`, `Integer(i) == Real(i as f64)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ValueKey {
    Null,
    Int(i64),
    Real(u64),
    Text(String),
    Blob(Vec<u8>),
}

impl ValueKey {
    /// Converts a [`Value`] into a canonical [`ValueKey`].
    pub fn from_value(v: &Value) -> Self {
        match v {
            Value::Null => ValueKey::Null,
            Value::Integer(i) => ValueKey::Int(*i),
            Value::Real(r) => {
                if r.is_nan() {
                    return ValueKey::Null;
                }
                let norm = if *r == 0.0 { 0.0 } else { *r };
                if norm.is_finite() && norm.fract() == 0.0 {
                    const MIN_F: f64 = -9223372036854775808.0;
                    const MAX_EXCL_F: f64 = 9223372036854775808.0;
                    if (MIN_F..MAX_EXCL_F).contains(&norm) {
                        let i = norm as i64;
                        if (i as f64) == norm {
                            return ValueKey::Int(i);
                        }
                    }
                }
                ValueKey::Real(norm.to_bits())
            }
            Value::Text(s) => ValueKey::Text(s.clone()),
            Value::Blob(b) => ValueKey::Blob(b.clone()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affinity_rules_match_sqlite_spec() {
        assert_eq!(Affinity::from_type_name("INTEGER"), Affinity::Integer);
        assert_eq!(Affinity::from_type_name("BIGINT"), Affinity::Integer);
        assert_eq!(Affinity::from_type_name("TINYINT"), Affinity::Integer);
        assert_eq!(Affinity::from_type_name("VARCHAR(255)"), Affinity::Text);
        assert_eq!(Affinity::from_type_name("CLOB"), Affinity::Text);
        assert_eq!(Affinity::from_type_name("TEXT"), Affinity::Text);
        assert_eq!(Affinity::from_type_name("BLOB"), Affinity::Blob);
        assert_eq!(Affinity::from_type_name(""), Affinity::Blob);
        assert_eq!(Affinity::from_type_name("REAL"), Affinity::Real);
        assert_eq!(Affinity::from_type_name("DOUBLE PRECISION"), Affinity::Real);
        assert_eq!(Affinity::from_type_name("FLOAT"), Affinity::Real);
        assert_eq!(Affinity::from_type_name("NUMERIC"), Affinity::Numeric);
        assert_eq!(Affinity::from_type_name("DECIMAL(10,5)"), Affinity::Numeric);
        assert_eq!(Affinity::from_type_name("BOOLEAN"), Affinity::Numeric);
        assert_eq!(Affinity::from_type_name("DATETIME"), Affinity::Numeric);
    }

    #[test]
    fn affinity_apply_coercions() {
        assert_eq!(
            Affinity::Integer.apply(Value::Text("42".into())),
            Value::Integer(42)
        );
        assert_eq!(
            Affinity::Integer.apply(Value::Real(7.0)),
            Value::Integer(7)
        );
        assert_eq!(
            Affinity::Integer.apply(Value::Real(7.5)),
            Value::Real(7.5)
        );
        assert_eq!(
            Affinity::Text.apply(Value::Integer(99)),
            Value::Text("99".into())
        );
        assert_eq!(
            Affinity::Real.apply(Value::Integer(3)),
            Value::Real(3.0)
        );
        assert_eq!(
            Affinity::Blob.apply(Value::Text("123".into())),
            Value::Text("123".into())
        );
    }

    #[test]
    fn total_storage_class_order_and_int_real_bridge() {
        let vals = [
            Value::Null,
            Value::Real(f64::NEG_INFINITY),
            Value::Integer(i64::MIN),
            Value::Integer(-1),
            Value::Real(-0.5),
            Value::Integer(0),
            Value::Real(0.0),
            Value::Integer(1),
            Value::Real(1.5),
            Value::Integer(i64::MAX),
            Value::Real(f64::INFINITY),
            Value::Text("".into()),
            Value::Text("a".into()),
            Value::Text("b".into()),
            Value::Blob(vec![]),
            Value::Blob(vec![0]),
            Value::Blob(vec![1]),
        ];
        for i in 0..vals.len() {
            assert_eq!(compare_value(&vals[i], &vals[i]), Ordering::Equal);
            for j in 0..vals.len() {
                let c1 = compare_value(&vals[i], &vals[j]);
                let c2 = compare_value(&vals[j], &vals[i]);
                assert_eq!(c1, c2.reverse());
            }
        }
        assert_eq!(
            compare_value(&Value::Integer(0), &Value::Real(-0.0)),
            Ordering::Equal
        );
        assert_eq!(
            compare_value(&Value::Integer(i64::MAX), &Value::Real(i64::MAX as f64)),
            Ordering::Less
        );
        assert_eq!(
            compare_value(&Value::Null, &Value::Real(f64::NAN)),
            Ordering::Equal
        );
    }

    #[test]
    fn three_valued_logic_laws() {
        let all = [TriBool::True, TriBool::False, TriBool::Unknown];
        for &a in &all {
            assert_eq!(a.not().not(), a);
            for &b in &all {
                assert_eq!(a.and(b), b.and(a));
                assert_eq!(a.or(b), b.or(a));
                // De Morgan
                assert_eq!(a.and(b).not(), a.not().or(b.not()));
                assert_eq!(a.or(b).not(), a.not().and(b.not()));
                // Absorption
                assert_eq!(a.and(a.or(b)), a);
                assert_eq!(a.or(a.and(b)), a);
            }
        }
        assert_eq!(sql_eq(&Value::Null, &Value::Null), TriBool::Unknown);
        assert_eq!(sql_is(&Value::Null, &Value::Null), TriBool::True);
    }
}
