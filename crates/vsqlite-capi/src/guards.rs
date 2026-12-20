//! Pure-Rust, panic-free FFI boundary guards verified by Kani bounded model checking.
//!
//! Keeping pointer/length/index validation and integer conversions in pure Rust
//! allows Kani to prove absence of overflows, out-of-bounds indexing, and silent
//! truncation across all inputs before any `unsafe` pointer dereference occurs.

use std::ffi::c_int;

/// Open flag constants (mirrored from `lib.rs` so `guards` stays self-contained).
pub const FLAG_OPEN_READONLY: c_int = 0x0000_0001;
pub const FLAG_OPEN_READWRITE: c_int = 0x0000_0002;
pub const FLAG_OPEN_CREATE: c_int = 0x0000_0004;
pub const FLAG_OPEN_MEMORY: c_int = 0x0000_0080;

/// Interpretation of a SQLite `nByte` parameter for NUL-terminated strings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CStrLenSpec {
    /// `nByte < 0`: read up to the first NUL terminator.
    NullTerminated,
    /// `nByte >= 0`: read at most `n` bytes, stopping early at any NUL byte.
    Bounded(usize),
}

/// Validates a non-negative C byte length (`sqlite3_bind_blob`, explicit slices).
///
/// Returns `None` for any negative length so callers cleanly return `SQLITE_MISUSE`
/// instead of sign-extending or wrapping a negative `c_int` into `usize`.
#[inline]
pub fn slice_len_guard(len: c_int) -> Option<usize> {
    if len < 0 {
        None
    } else {
        usize::try_from(len).ok()
    }
}

/// Classifies a SQLite `nByte` parameter (`sqlite3_prepare_v2`, `sqlite3_bind_text`).
#[inline]
pub fn cstr_byte_len_guard(n_byte: c_int) -> CStrLenSpec {
    match slice_len_guard(n_byte) {
        Some(n) => CStrLenSpec::Bounded(n),
        None => CStrLenSpec::NullTerminated,
    }
}

/// Computes the effective prefix length inside `buf` bounded by `max_len`,
/// stopping at the first embedded NUL byte (`0u8`).
#[inline]
pub fn bounded_cstr_prefix_len(buf: &[u8], max_len: usize) -> usize {
    let limit = if max_len < buf.len() {
        max_len
    } else {
        buf.len()
    };
    let mut i = 0usize;
    while i < limit {
        if buf[i] == 0 {
            return i;
        }
        i += 1;
    }
    limit
}

/// Converts a 1-based SQLite parameter index (`1..=param_count`) into a
/// bounds-checked 0-based Rust slice index (`0..param_count`).
#[inline]
pub fn bind_index_to_zero_based(idx: c_int, param_count: usize) -> Option<usize> {
    if idx <= 0 {
        return None;
    }
    let one_based = usize::try_from(idx).ok()?;
    let zero_based = one_based.checked_sub(1)?;
    if zero_based < param_count {
        Some(zero_based)
    } else {
        None
    }
}

/// Validates a 0-based SQLite column index (`0..col_count`).
#[inline]
pub fn col_index_guard(i_col: c_int, col_count: usize) -> Option<usize> {
    let idx = slice_len_guard(i_col)?;
    if idx < col_count {
        Some(idx)
    } else {
        None
    }
}

/// Safely copies `n_byte` bytes from `src` for `SQLITE_TRANSIENT` bindings.
///
/// Returns `None` if `n_byte < 0` or `n_byte as usize > src.len()`.
#[inline]
pub fn copy_transient_bytes(src: &[u8], n_byte: c_int) -> Option<Vec<u8>> {
    let len = slice_len_guard(n_byte)?;
    if len > src.len() {
        return None;
    }
    Some(src[..len].to_vec())
}

/// Saturating conversion from `i64` to C `int` (`c_int`), preventing silent wraparound.
#[inline]
pub fn i64_to_c_int_saturating(v: i64) -> c_int {
    let min = i64::from(c_int::MIN);
    let max = i64::from(c_int::MAX);
    if v < min {
        c_int::MIN
    } else if v > max {
        c_int::MAX
    } else {
        v as c_int
    }
}

/// Saturating conversion from `usize` to C `int` (`c_int`), preventing negative wraparound.
#[inline]
pub fn usize_to_c_int_saturating(v: usize) -> c_int {
    let max = c_int::MAX as usize;
    if v > max {
        c_int::MAX
    } else {
        v as c_int
    }
}

/// Validates `sqlite3_open_v2` flags per SQLite3 rules:
/// - `READONLY` and `READWRITE` are mutually exclusive.
/// - `READONLY` cannot be combined with `CREATE`.
/// - At least one of `READONLY`, `READWRITE`, or `MEMORY` must be specified.
#[inline]
pub fn validate_open_flags(flags: c_int) -> bool {
    let readonly = (flags & FLAG_OPEN_READONLY) != 0;
    let readwrite = (flags & FLAG_OPEN_READWRITE) != 0;
    let create = (flags & FLAG_OPEN_CREATE) != 0;
    let memory = (flags & FLAG_OPEN_MEMORY) != 0;

    if readonly && (readwrite || create) {
        return false;
    }
    if !readonly && !readwrite && !memory {
        return false;
    }
    true
}

/// Allocates an owned NUL-terminated byte buffer containing `bytes` followed by `0u8`.
#[inline]
pub fn nul_terminated_bytes(bytes: &[u8]) -> Box<[u8]> {
    let mut out = Vec::with_capacity(bytes.len().saturating_add(1));
    out.extend_from_slice(bytes);
    out.push(0);
    out.into_boxed_slice()
}

/// Splits `sql` at the end of the first SQL statement (first `;` outside of
/// single/double-quoted literals, `--` line comments, and `/* ... */` block comments).
///
/// Returns `(first_statement_without_trailing_semi, tail_byte_offset)` where
/// `tail_byte_offset <= sql.len()` is always a valid UTF-8 boundary.
pub fn sql_first_statement_end(sql: &str) -> (&str, usize) {
    let bytes = sql.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut in_single_quote = false;
    let mut in_double_quote = false;
    let mut in_line_comment = false;
    let mut in_block_comment = false;

    while i < len {
        let b = bytes[i];
        let next = if i + 1 < len { bytes[i + 1] } else { 0 };

        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
        } else if in_block_comment {
            if b == b'*' && next == b'/' {
                in_block_comment = false;
                i += 2;
            } else {
                i += 1;
            }
        } else if in_single_quote {
            if b == b'\'' {
                if next == b'\'' {
                    i += 2;
                } else {
                    in_single_quote = false;
                    i += 1;
                }
            } else {
                i += 1;
            }
        } else if in_double_quote {
            if b == b'"' {
                if next == b'"' {
                    i += 2;
                } else {
                    in_double_quote = false;
                    i += 1;
                }
            } else {
                i += 1;
            }
        } else if b == b'-' && next == b'-' {
            in_line_comment = true;
            i += 2;
        } else if b == b'/' && next == b'*' {
            in_block_comment = true;
            i += 2;
        } else if b == b'\'' {
            in_single_quote = true;
            i += 1;
        } else if b == b'"' {
            in_double_quote = true;
            i += 1;
        } else if b == b';' {
            return (&sql[..i], i + 1);
        } else {
            i += 1;
        }
    }

    (sql, len)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guard_boundaries_and_overflows() {
        assert_eq!(slice_len_guard(-1), None);
        assert_eq!(slice_len_guard(c_int::MIN), None);
        assert_eq!(slice_len_guard(0), Some(0));
        assert_eq!(slice_len_guard(42), Some(42));

        assert_eq!(cstr_byte_len_guard(-1), CStrLenSpec::NullTerminated);
        assert_eq!(cstr_byte_len_guard(0), CStrLenSpec::Bounded(0));
        assert_eq!(cstr_byte_len_guard(10), CStrLenSpec::Bounded(10));

        assert_eq!(bounded_cstr_prefix_len(b"abc\0def", 10), 3);
        assert_eq!(bounded_cstr_prefix_len(b"abcdef", 4), 4);
        assert_eq!(bounded_cstr_prefix_len(b"abcdef", 0), 0);

        assert_eq!(bind_index_to_zero_based(0, 3), None);
        assert_eq!(bind_index_to_zero_based(-1, 3), None);
        assert_eq!(bind_index_to_zero_based(1, 3), Some(0));
        assert_eq!(bind_index_to_zero_based(3, 3), Some(2));
        assert_eq!(bind_index_to_zero_based(4, 3), None);

        assert_eq!(col_index_guard(-1, 2), None);
        assert_eq!(col_index_guard(0, 2), Some(0));
        assert_eq!(col_index_guard(1, 2), Some(1));
        assert_eq!(col_index_guard(2, 2), None);

        assert_eq!(copy_transient_bytes(b"hello", -1), None);
        assert_eq!(copy_transient_bytes(b"hello", 6), None);
        assert_eq!(copy_transient_bytes(b"hello", 3), Some(b"hel".to_vec()));

        assert_eq!(i64_to_c_int_saturating(i64::MAX), c_int::MAX);
        assert_eq!(i64_to_c_int_saturating(i64::MIN), c_int::MIN);
        assert_eq!(i64_to_c_int_saturating(-123), -123);

        assert_eq!(usize_to_c_int_saturating(usize::MAX), c_int::MAX);
        assert_eq!(usize_to_c_int_saturating(0), 0);

        assert!(validate_open_flags(FLAG_OPEN_READONLY));
        assert!(validate_open_flags(FLAG_OPEN_READWRITE | FLAG_OPEN_CREATE));
        assert!(validate_open_flags(FLAG_OPEN_MEMORY));
        assert!(!validate_open_flags(0));
        assert!(!validate_open_flags(FLAG_OPEN_READONLY | FLAG_OPEN_READWRITE));
        assert!(!validate_open_flags(FLAG_OPEN_READONLY | FLAG_OPEN_CREATE));

        let (stmt, tail) = sql_first_statement_end("SELECT 'a;b' -- ; comment\n; SELECT 2;");
        assert_eq!(stmt, "SELECT 'a;b' -- ; comment\n");
        assert_eq!(&"SELECT 'a;b' -- ; comment\n; SELECT 2;"[tail..], " SELECT 2;");

        let nul = nul_terminated_bytes(b"abc");
        assert_eq!(&*nul, b"abc\0");
    }
}
