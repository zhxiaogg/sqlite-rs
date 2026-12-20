//! Kani bounded model checking harnesses for `vsqlite-capi` FFI boundary guards.
//!
//! Run with: `cargo kani -p vsqlite-capi`

#![cfg(kani)]

use std::ffi::c_int;

use crate::guards::{
    bind_index_to_zero_based, bounded_cstr_prefix_len, col_index_guard, copy_transient_bytes,
    cstr_byte_len_guard, i64_to_c_int_saturating, nul_terminated_bytes, slice_len_guard,
    usize_to_c_int_saturating, validate_open_flags, CStrLenSpec, FLAG_OPEN_CREATE,
    FLAG_OPEN_READONLY, FLAG_OPEN_READWRITE,
};

#[kani::proof]
fn proof_slice_len_guard_total_and_non_negative() {
    let len: c_int = kani::any();
    match slice_len_guard(len) {
        None => assert!(len < 0),
        Some(n) => {
            assert!(len >= 0);
            assert_eq!(n, len as usize);
        }
    }
}

#[kani::proof]
fn proof_cstr_byte_len_guard_partition() {
    let n_byte: c_int = kani::any();
    match cstr_byte_len_guard(n_byte) {
        CStrLenSpec::NullTerminated => assert!(n_byte < 0),
        CStrLenSpec::Bounded(n) => {
            assert!(n_byte >= 0);
            assert_eq!(n, n_byte as usize);
        }
    }
}

#[kani::proof]
fn proof_bind_index_to_zero_based_in_bounds() {
    let idx: c_int = kani::any();
    let param_count: usize = kani::any();
    kani::assume(param_count <= 1024);

    match bind_index_to_zero_based(idx, param_count) {
        None => {
            assert!(idx <= 0 || (idx as usize) > param_count);
        }
        Some(zero_idx) => {
            assert!(idx >= 1);
            assert!(zero_idx < param_count);
            assert_eq!(zero_idx + 1, idx as usize);
        }
    }
}

#[kani::proof]
fn proof_col_index_guard_in_bounds() {
    let i_col: c_int = kani::any();
    let col_count: usize = kani::any();
    kani::assume(col_count <= 1024);

    match col_index_guard(i_col, col_count) {
        None => assert!(i_col < 0 || (i_col as usize) >= col_count),
        Some(idx) => {
            assert!(i_col >= 0);
            assert!(idx < col_count);
            assert_eq!(idx, i_col as usize);
        }
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn proof_copy_transient_bytes_bounds_and_equality() {
    let buf: [u8; 16] = kani::any();
    let src_len: usize = kani::any();
    kani::assume(src_len <= buf.len());
    let n_byte: c_int = kani::any();

    let src = &buf[..src_len];
    match copy_transient_bytes(src, n_byte) {
        None => assert!(n_byte < 0 || (n_byte as usize) > src_len),
        Some(copied) => {
            assert!(n_byte >= 0);
            assert_eq!(copied.len(), n_byte as usize);
            assert_eq!(copied.as_slice(), &src[..n_byte as usize]);
        }
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn proof_bounded_cstr_prefix_len_no_oob_and_stops_at_nul() {
    let buf: [u8; 16] = kani::any();
    let max_len: usize = kani::any();
    kani::assume(max_len <= 32);

    let prefix_len = bounded_cstr_prefix_len(&buf, max_len);
    assert!(prefix_len <= buf.len());
    assert!(prefix_len <= max_len);
    for i in 0..prefix_len {
        assert!(buf[i] != 0);
    }
    if prefix_len < buf.len() && prefix_len < max_len {
        assert_eq!(buf[prefix_len], 0);
    }
}

#[kani::proof]
fn proof_integer_truncation_and_saturation_safety() {
    let v_i64: i64 = kani::any();
    let c_v = i64_to_c_int_saturating(v_i64);
    if v_i64 < i64::from(c_int::MIN) {
        assert_eq!(c_v, c_int::MIN);
    } else if v_i64 > i64::from(c_int::MAX) {
        assert_eq!(c_v, c_int::MAX);
    } else {
        assert_eq!(i64::from(c_v), v_i64);
    }

    let v_usize: usize = kani::any();
    let c_u = usize_to_c_int_saturating(v_usize);
    assert!(c_u >= 0);
    if v_usize > c_int::MAX as usize {
        assert_eq!(c_u, c_int::MAX);
    } else {
        assert_eq!(c_u as usize, v_usize);
    }
}

#[kani::proof]
fn proof_validate_open_flags_rejects_conflicting_modes() {
    let flags: c_int = kani::any();
    if validate_open_flags(flags) {
        let readonly = (flags & FLAG_OPEN_READONLY) != 0;
        let readwrite = (flags & FLAG_OPEN_READWRITE) != 0;
        let create = (flags & FLAG_OPEN_CREATE) != 0;
        assert!(!(readonly && readwrite));
        assert!(!(readonly && create));
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn proof_nul_terminated_bytes_always_nul_terminated() {
    let buf: [u8; 16] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= buf.len());

    let out = nul_terminated_bytes(&buf[..len]);
    assert_eq!(out.len(), len + 1);
    assert_eq!(out[len], 0);
    assert_eq!(&out[..len], &buf[..len]);
}
