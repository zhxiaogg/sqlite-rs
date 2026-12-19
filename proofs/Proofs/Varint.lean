/-
  Formal proofs for SQLite3 1–9 byte varint codec.
  Directly verifies the Aeneas-translated Rust functions
  `vsqlite_core.varint.decode_varint` and `vsqlite_core.varint.encode_varint`
  from `Proofs.Generated.VsqliteCore` against `Specs.Varint`.
-/
import Aeneas
import Specs.Varint
import Proofs.Generated.VsqliteCore

open Aeneas Aeneas.Std Result
open vsqlite_core vsqlite_core.varint
open VSqlite.Specs

namespace VSqlite.Proofs.Varint

/-! ### Reusable BitVec / Nat helper lemmas for SQLite3 varints -/

private theorem bv8_and_127_toNat (b : BitVec 8) : (b &&& 127#8).toNat = b.toNat % 128 := by
  have h : (127#8 : BitVec 8) = BitVec.ofNat 8 (2^7 - 1) := rfl
  rw [h, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

private theorem bv64_and_127_toNat (x : BitVec 64) : (x &&& 127#64).toNat = x.toNat % 128 := by
  have h : (127#64 : BitVec 64) = BitVec.ofNat 64 (2^7 - 1) := rfl
  rw [h, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 7

private theorem bv64_and_255_toNat (x : BitVec 64) : (x &&& 255#64).toNat = x.toNat % 256 := by
  have h : (255#64 : BitVec 64) = BitVec.ofNat 64 (2^8 - 1) := rfl
  rw [h, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

private theorem bv64_shl7_or_toNat (a d : BitVec 64)
    (ha : a.toNat < 2^57) (hd : d.toNat < 128) :
    ((a <<< 7) ||| d).toNat = a.toNat * 128 + d.toNat := by
  have hdisj : (a <<< 7) &&& d = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h7 : i < 7
    · simp [h7]
    · have hpow : (2 : Nat)^7 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
      have hd_bit : d[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hd hpow)
      simp [hd_bit]
  have hadd : ((a <<< 7) ||| d) = (a <<< 7) + d := by
    symm
    exact BitVec.add_eq_or_of_and_eq_zero (a <<< 7) d hdisj
  rw [hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have : a.toNat * 2^7 < 2^64 := by omega
  omega

private theorem bv64_shl8_or_toNat (a d : BitVec 64)
    (ha : a.toNat < 2^56) (hd : d.toNat < 256) :
    ((a <<< 8) ||| d).toNat = a.toNat * 256 + d.toNat := by
  have hdisj : (a <<< 8) &&& d = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h8 : i < 8
    · simp [h8]
    · have hpow : (2 : Nat)^8 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
      have hd_bit : d[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hd hpow)
      simp [hd_bit]
  have hadd : ((a <<< 8) ||| d) = (a <<< 8) + d := by
    symm
    exact BitVec.add_eq_or_of_and_eq_zero (a <<< 8) d hdisj
  rw [hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have : a.toNat * 2^8 < 2^64 := by omega
  omega

private theorem bv8_or_128_toNat (b : BitVec 8) (hb : b.toNat < 128) :
    (b ||| 128#8).toNat = 128 + b.toNat := by
  have hdisj : b &&& 128#8 = 0#8 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp
    | 4, _ => simp
    | 5, _ => simp
    | 6, _ => simp
    | 7, _ =>
      have hbit : b[7] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow hb
      simp [hbit]
  have hadd : (b ||| 128#8) = b + 128#8 := by
    symm
    exact BitVec.add_eq_or_of_and_eq_zero b 128#8 hdisj
  rw [hadd, BitVec.toNat_add]
  have : (128#8 : BitVec 8).toNat = 128 := rfl
  omega

/-! ### Helper lemmas for Aeneas `Std.U8` / `Std.U64` operations -/

private theorem u8_and_127_val (b : Std.U8) : (b &&& 127#u8).val = b.val % 128 := by
  change (b.bv &&& 127#8).toNat = b.bv.toNat % 128
  exact bv8_and_127_toNat b.bv

private theorem u64_and_127_val (x : Std.U64) : (x &&& 127#u64).val = x.val % 128 := by
  change (x.bv &&& 127#64).toNat = x.bv.toNat % 128
  exact bv64_and_127_toNat x.bv

private theorem u64_and_255_val (x : Std.U64) : (x &&& 255#u64).val = x.val % 256 := by
  change (x.bv &&& 255#64).toNat = x.bv.toNat % 256
  exact bv64_and_255_toNat x.bv

private theorem u64_cast_u8_val (x : Std.U64) :
    (UScalar.cast .U8 x).val = x.val % 256 := by
  change (x.bv.setWidth 8).toNat = x.bv.toNat % 256
  simp [BitVec.toNat_setWidth]

private theorem u8_cast_u64_val (b : Std.U8) :
    (UScalar.cast .U64 b).val = b.val := by
  change (b.bv.setWidth 64).toNat = b.bv.toNat
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by decide))

private theorem u8_or_128_val (b : Std.U8) (hb : b.val < 128) :
    (b ||| 128#u8).val = 128 + b.val := by
  change (b.bv ||| 128#8).toNat = 128 + b.bv.toNat
  exact bv8_or_128_toNat b.bv hb

private theorem u64_shl7_or_val (a s d : Std.U64)
    (hs : s.bv = a.bv <<< 7) (ha : a.val < 2^57) (hd : d.val < 128) :
    (s ||| d).val = a.val * 128 + d.val := by
  change (s.bv ||| d.bv).toNat = a.bv.toNat * 128 + d.bv.toNat
  rw [hs]
  exact bv64_shl7_or_toNat a.bv d.bv ha hd

private theorem u64_shl8_or_val (a s d : Std.U64)
    (hs : s.bv = a.bv <<< 8) (ha : a.val < 2^56) (hd : d.val < 256) :
    (s ||| d).val = a.val * 256 + d.val := by
  change (s.bv ||| d.bv).toNat = a.bv.toNat * 256 + d.bv.toNat
  rw [hs]
  exact bv64_shl8_or_toNat a.bv d.bv ha hd

private theorem u64_shr_val (v : Std.U64) (k : Nat) (s : Std.U64)
    (hs : s.bv = v.bv >>> k) : s.val = v.val / 2^k := by
  change s.bv.toNat = v.bv.toNat / 2^k
  rw [hs, BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_eq_div_pow v.bv.toNat k

private theorem encode_cont_byte_val (v : Std.U64) (k : Nat) (s : Std.U64)
    (hs : s.bv = v.bv >>> k) :
    (((UScalar.cast .U8 (s &&& 127#u64)) ||| 128#u8) : Std.U8).val = 128 + (v.val / 2^k) % 128 := by
  have hs_val : s.val = v.val / 2^k := u64_shr_val v k s hs
  have h1 : (s &&& 127#u64).val = (v.val / 2^k) % 128 := by
    rw [u64_and_127_val, hs_val]
  have h2 : (UScalar.cast .U8 (s &&& 127#u64)).val = (v.val / 2^k) % 128 := by
    rw [u64_cast_u8_val, h1]; omega
  rw [u8_or_128_val _ (by omega), h2]

private theorem encode_last7_byte_val (v : Std.U64) :
    (UScalar.cast .U8 (v &&& 127#u64)).val = v.val % 128 := by
  rw [u64_cast_u8_val, u64_and_127_val]; omega

private theorem encode_last8_byte_val (v : Std.U64) :
    (UScalar.cast .U8 (v &&& 255#u64)).val = v.val % 256 := by
  rw [u64_cast_u8_val, u64_and_255_val]; omega

private theorem ui64_le_iff (value : Std.U64) (c : UInt64) :
    (UInt64.ofBitVec value.bv ≤ c) ↔ (value.val ≤ c.toNat) := by
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofBitVec]
  rfl

/-! ### Total, panic-free decoding & encoding directly on Aeneas-translated Rust -/

/-- Total, panic-free decoding: `decode_varint` never panics on any `&[u8]` slice,
    and any `Ok (v, n)` result satisfies `1 ≤ n ≤ 9` and `n ≤ input.length`. -/
theorem decode_varint_total (input : Slice Std.U8) :
    decode_varint input ⦃ r =>
      ∀ v n, r = core.result.Result.Ok (v, n) →
        1 ≤ n.val ∧ n.val ≤ 9 ∧ n.val ≤ input.length ⦄ := by
  unfold decode_varint
  step*
  all_goals
    intro v n h
    cases h
    scalar_tac

set_option maxHeartbeats 800000 in
/-- Total, panic-free encoding: `encode_varint` never panics on any `u64` and `[u8; 9]`,
    and always writes between 1 and 9 bytes (equal to `varintEncodedLen`). -/
@[step]
theorem encode_varint_total (value : Std.U64) (out : Array Std.U8 9#usize) :
    encode_varint value out ⦃ n _out' =>
      1 ≤ n.val ∧ n.val ≤ 9 ∧ n.val = varintEncodedLen (UInt64.ofBitVec value.bv) ⦄ := by
  unfold encode_varint
  by_cases h1 : value ≤ 127#u64
  · simp only [h1, ↓reduceIte]; step*
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    unfold varintEncodedLen
    have h1' : UInt64.ofBitVec value.bv ≤ 0x7f := (ui64_le_iff value 0x7f).2 (by show value.val ≤ 127; scalar_tac)
    simp [h1']
  · simp only [h1, ↓reduceIte]
    by_cases h2 : value ≤ 16383#u64
    · simp only [h2, ↓reduceIte]; step*
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      unfold varintEncodedLen
      have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
      have h2' : UInt64.ofBitVec value.bv ≤ 0x3fff := (ui64_le_iff value 0x3fff).2 (by show value.val ≤ 16383; scalar_tac)
      simp [h1', h2']
    · simp only [h2, ↓reduceIte]
      by_cases h3 : value ≤ 2097151#u64
      · simp only [h3, ↓reduceIte]; step*
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        unfold varintEncodedLen
        have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
        have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
        have h3' : UInt64.ofBitVec value.bv ≤ 0x1fffff := (ui64_le_iff value 0x1fffff).2 (by show value.val ≤ 2097151; scalar_tac)
        simp [h1', h2', h3']
      · simp only [h3, ↓reduceIte]
        by_cases h4 : value ≤ 268435455#u64
        · simp only [h4, ↓reduceIte]; step*
          refine ⟨by scalar_tac, by scalar_tac, ?_⟩
          unfold varintEncodedLen
          have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
          have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
          have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
          have h4' : UInt64.ofBitVec value.bv ≤ 0x0fffffff := (ui64_le_iff value 0x0fffffff).2 (by show value.val ≤ 268435455; scalar_tac)
          simp [h1', h2', h3', h4']
        · simp only [h4, ↓reduceIte]
          by_cases h5 : value ≤ 34359738367#u64
          · simp only [h5, ↓reduceIte]; step*
            refine ⟨by scalar_tac, by scalar_tac, ?_⟩
            unfold varintEncodedLen
            have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
            have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
            have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
            have h4' : ¬(UInt64.ofBitVec value.bv ≤ 0x0fffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 268435455); scalar_tac
            have h5' : UInt64.ofBitVec value.bv ≤ 0x07ffffffff := (ui64_le_iff value 0x07ffffffff).2 (by show value.val ≤ 34359738367; scalar_tac)
            simp [h1', h2', h3', h4', h5']
          · simp only [h5, ↓reduceIte]
            by_cases h6 : value ≤ 4398046511103#u64
            · simp only [h6, ↓reduceIte]; step*
              refine ⟨by scalar_tac, by scalar_tac, ?_⟩
              unfold varintEncodedLen
              have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
              have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
              have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
              have h4' : ¬(UInt64.ofBitVec value.bv ≤ 0x0fffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 268435455); scalar_tac
              have h5' : ¬(UInt64.ofBitVec value.bv ≤ 0x07ffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 34359738367); scalar_tac
              have h6' : UInt64.ofBitVec value.bv ≤ 0x03ffffffffff := (ui64_le_iff value 0x03ffffffffff).2 (by show value.val ≤ 4398046511103; scalar_tac)
              simp [h1', h2', h3', h4', h5', h6']
            · simp only [h6, ↓reduceIte]
              by_cases h7 : value ≤ 562949953421311#u64
              · simp only [h7, ↓reduceIte]; step*
                refine ⟨by scalar_tac, by scalar_tac, ?_⟩
                unfold varintEncodedLen
                have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
                have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
                have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
                have h4' : ¬(UInt64.ofBitVec value.bv ≤ 0x0fffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 268435455); scalar_tac
                have h5' : ¬(UInt64.ofBitVec value.bv ≤ 0x07ffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 34359738367); scalar_tac
                have h6' : ¬(UInt64.ofBitVec value.bv ≤ 0x03ffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 4398046511103); scalar_tac
                have h7' : UInt64.ofBitVec value.bv ≤ 0x01ffffffffffff := (ui64_le_iff value 0x01ffffffffffff).2 (by show value.val ≤ 562949953421311; scalar_tac)
                simp [h1', h2', h3', h4', h5', h6', h7']
              · simp only [h7, ↓reduceIte]
                by_cases h8 : value ≤ 72057594037927935#u64
                · simp only [h8, ↓reduceIte]; step*
                  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
                  unfold varintEncodedLen
                  have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
                  have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
                  have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
                  have h4' : ¬(UInt64.ofBitVec value.bv ≤ 0x0fffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 268435455); scalar_tac
                  have h5' : ¬(UInt64.ofBitVec value.bv ≤ 0x07ffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 34359738367); scalar_tac
                  have h6' : ¬(UInt64.ofBitVec value.bv ≤ 0x03ffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 4398046511103); scalar_tac
                  have h7' : ¬(UInt64.ofBitVec value.bv ≤ 0x01ffffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 562949953421311); scalar_tac
                  have h8' : UInt64.ofBitVec value.bv ≤ 0x00ffffffffffffff := (ui64_le_iff value 0x00ffffffffffffff).2 (by show value.val ≤ 72057594037927935; scalar_tac)
                  simp [h1', h2', h3', h4', h5', h6', h7', h8']
                · simp only [h8, ↓reduceIte]; step*
                  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
                  unfold varintEncodedLen
                  have h1' : ¬(UInt64.ofBitVec value.bv ≤ 0x7f) := by rw [ui64_le_iff]; show ¬(value.val ≤ 127); scalar_tac
                  have h2' : ¬(UInt64.ofBitVec value.bv ≤ 0x3fff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 16383); scalar_tac
                  have h3' : ¬(UInt64.ofBitVec value.bv ≤ 0x1fffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 2097151); scalar_tac
                  have h4' : ¬(UInt64.ofBitVec value.bv ≤ 0x0fffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 268435455); scalar_tac
                  have h5' : ¬(UInt64.ofBitVec value.bv ≤ 0x07ffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 34359738367); scalar_tac
                  have h6' : ¬(UInt64.ofBitVec value.bv ≤ 0x03ffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 4398046511103); scalar_tac
                  have h7' : ¬(UInt64.ofBitVec value.bv ≤ 0x01ffffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 562949953421311); scalar_tac
                  have h8' : ¬(UInt64.ofBitVec value.bv ≤ 0x00ffffffffffffff) := by rw [ui64_le_iff]; show ¬(value.val ≤ 72057594037927935); scalar_tac
                  simp [h1', h2', h3', h4', h5', h6', h7', h8']

/-! ### Exact arithmetic specification of `decode_varint` on any 9-byte array -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- Exact value specification of `decode_varint` on a 9-byte buffer, given concrete byte values. -/
private theorem decode_varint_arr9_val (arr : Array Std.U8 9#usize)
    (b0v b1v b2v b3v b4v b5v b6v b7v b8v : Nat)
    (h0 : ((arr.to_slice.val)[0]'(by scalar_tac)).val = b0v)
    (h1 : ((arr.to_slice.val)[1]'(by scalar_tac)).val = b1v)
    (h2 : ((arr.to_slice.val)[2]'(by scalar_tac)).val = b2v)
    (h3 : ((arr.to_slice.val)[3]'(by scalar_tac)).val = b3v)
    (h4 : ((arr.to_slice.val)[4]'(by scalar_tac)).val = b4v)
    (h5 : ((arr.to_slice.val)[5]'(by scalar_tac)).val = b5v)
    (h6 : ((arr.to_slice.val)[6]'(by scalar_tac)).val = b6v)
    (h7 : ((arr.to_slice.val)[7]'(by scalar_tac)).val = b7v)
    (h8 : ((arr.to_slice.val)[8]'(by scalar_tac)).val = b8v) :
    decode_varint (Array.to_slice arr) ⦃ r =>
      (b0v < 128 → ∃ v, r = core.result.Result.Ok (v, 1#usize) ∧ v.val = b0v) ∧
      (128 ≤ b0v → b1v < 128 → ∃ v, r = core.result.Result.Ok (v, 2#usize) ∧
        v.val = (b0v % 128) * 128 + b1v) ∧
      (128 ≤ b0v → 128 ≤ b1v → b2v < 128 → ∃ v, r = core.result.Result.Ok (v, 3#usize) ∧
        v.val = ((b0v % 128) * 128 + b1v % 128) * 128 + b2v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → b3v < 128 → ∃ v, r = core.result.Result.Ok (v, 4#usize) ∧
        v.val = (((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → 128 ≤ b3v → b4v < 128 →
        ∃ v, r = core.result.Result.Ok (v, 5#usize) ∧
        v.val = ((((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v % 128) * 128 + b4v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → 128 ≤ b3v → 128 ≤ b4v → b5v < 128 →
        ∃ v, r = core.result.Result.Ok (v, 6#usize) ∧
        v.val = (((((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v % 128) * 128 + b4v % 128) * 128 + b5v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → 128 ≤ b3v → 128 ≤ b4v → 128 ≤ b5v → b6v < 128 →
        ∃ v, r = core.result.Result.Ok (v, 7#usize) ∧
        v.val = ((((((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v % 128) * 128 + b4v % 128) * 128 + b5v % 128) * 128 + b6v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → 128 ≤ b3v → 128 ≤ b4v → 128 ≤ b5v → 128 ≤ b6v → b7v < 128 →
        ∃ v, r = core.result.Result.Ok (v, 8#usize) ∧
        v.val = (((((((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v % 128) * 128 + b4v % 128) * 128 + b5v % 128) * 128 + b6v % 128) * 128 + b7v) ∧
      (128 ≤ b0v → 128 ≤ b1v → 128 ≤ b2v → 128 ≤ b3v → 128 ≤ b4v → 128 ≤ b5v → 128 ≤ b6v → 128 ≤ b7v →
        ∃ v, r = core.result.Result.Ok (v, 9#usize) ∧
        v.val = ((((((((b0v % 128) * 128 + b1v % 128) * 128 + b2v % 128) * 128 + b3v % 128) * 128 + b4v % 128) * 128 + b5v % 128) * 128 + b6v % 128) * 128 + b7v % 128) * 256 + b8v) ⦄ := by
  unfold decode_varint
  step*
  -- Remaining 8 goals correspond to terminating at bytes 1..=8 (byte 0 & dead `len < k` closed by `step*`).
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hlt1 : b1v < 128 := by rw [← hb1]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => ⟨_, rfl, by omega⟩,
            fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
            fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hlt2 : b2v < 128 := by rw [← hb2]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => ⟨_, rfl, by omega⟩,
            fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hlt3 : b3v < 128 := by rw [← hb3]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => ⟨_, rfl, by omega⟩, fun _ _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hb4 : b4.val = b4v := by rw [congrArg UScalar.val b4_post, h4]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hge3 : 128 ≤ b3v := by rw [← hb3]; scalar_tac
    have hlt4 : b4v < 128 := by rw [← hb4]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    have hd4 : i12.val = b4v % 128 := by rw [i12_post, u8_cast_u64_val, i11_post, u8_and_127_val, hb4]
    have ha4 : acc4.val = acc3.val * 128 + i12.val := by
      rw [acc4_post]; exact u64_shl7_or_val acc3 i10 i12 i10_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ _ => ⟨_, rfl, by omega⟩,
            fun _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hb4 : b4.val = b4v := by rw [congrArg UScalar.val b4_post, h4]
    have hb5 : b5.val = b5v := by rw [congrArg UScalar.val b5_post, h5]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hge3 : 128 ≤ b3v := by rw [← hb3]; scalar_tac
    have hge4 : 128 ≤ b4v := by rw [← hb4]; scalar_tac
    have hlt5 : b5v < 128 := by rw [← hb5]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    have hd4 : i12.val = b4v % 128 := by rw [i12_post, u8_cast_u64_val, i11_post, u8_and_127_val, hb4]
    have ha4 : acc4.val = acc3.val * 128 + i12.val := by
      rw [acc4_post]; exact u64_shl7_or_val acc3 i10 i12 i10_post1 (by omega) (by omega)
    have hd5 : i15.val = b5v % 128 := by rw [i15_post, u8_cast_u64_val, i14_post, u8_and_127_val, hb5]
    have ha5 : acc5.val = acc4.val * 128 + i15.val := by
      rw [acc5_post]; exact u64_shl7_or_val acc4 i13 i15 i13_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => ⟨_, rfl, by omega⟩,
            fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hb4 : b4.val = b4v := by rw [congrArg UScalar.val b4_post, h4]
    have hb5 : b5.val = b5v := by rw [congrArg UScalar.val b5_post, h5]
    have hb6 : b6.val = b6v := by rw [congrArg UScalar.val b6_post, h6]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hge3 : 128 ≤ b3v := by rw [← hb3]; scalar_tac
    have hge4 : 128 ≤ b4v := by rw [← hb4]; scalar_tac
    have hge5 : 128 ≤ b5v := by rw [← hb5]; scalar_tac
    have hlt6 : b6v < 128 := by rw [← hb6]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    have hd4 : i12.val = b4v % 128 := by rw [i12_post, u8_cast_u64_val, i11_post, u8_and_127_val, hb4]
    have ha4 : acc4.val = acc3.val * 128 + i12.val := by
      rw [acc4_post]; exact u64_shl7_or_val acc3 i10 i12 i10_post1 (by omega) (by omega)
    have hd5 : i15.val = b5v % 128 := by rw [i15_post, u8_cast_u64_val, i14_post, u8_and_127_val, hb5]
    have ha5 : acc5.val = acc4.val * 128 + i15.val := by
      rw [acc5_post]; exact u64_shl7_or_val acc4 i13 i15 i13_post1 (by omega) (by omega)
    have hd6 : i18.val = b6v % 128 := by rw [i18_post, u8_cast_u64_val, i17_post, u8_and_127_val, hb6]
    have ha6 : acc6.val = acc5.val * 128 + i18.val := by
      rw [acc6_post]; exact u64_shl7_or_val acc5 i16 i18 i16_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega,
            fun _ _ _ _ _ _ _ => ⟨_, rfl, by omega⟩, fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hb4 : b4.val = b4v := by rw [congrArg UScalar.val b4_post, h4]
    have hb5 : b5.val = b5v := by rw [congrArg UScalar.val b5_post, h5]
    have hb6 : b6.val = b6v := by rw [congrArg UScalar.val b6_post, h6]
    have hb7 : b7.val = b7v := by rw [congrArg UScalar.val b7_post, h7]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hge3 : 128 ≤ b3v := by rw [← hb3]; scalar_tac
    have hge4 : 128 ≤ b4v := by rw [← hb4]; scalar_tac
    have hge5 : 128 ≤ b5v := by rw [← hb5]; scalar_tac
    have hge6 : 128 ≤ b6v := by rw [← hb6]; scalar_tac
    have hlt7 : b7v < 128 := by rw [← hb7]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    have hd4 : i12.val = b4v % 128 := by rw [i12_post, u8_cast_u64_val, i11_post, u8_and_127_val, hb4]
    have ha4 : acc4.val = acc3.val * 128 + i12.val := by
      rw [acc4_post]; exact u64_shl7_or_val acc3 i10 i12 i10_post1 (by omega) (by omega)
    have hd5 : i15.val = b5v % 128 := by rw [i15_post, u8_cast_u64_val, i14_post, u8_and_127_val, hb5]
    have ha5 : acc5.val = acc4.val * 128 + i15.val := by
      rw [acc5_post]; exact u64_shl7_or_val acc4 i13 i15 i13_post1 (by omega) (by omega)
    have hd6 : i18.val = b6v % 128 := by rw [i18_post, u8_cast_u64_val, i17_post, u8_and_127_val, hb6]
    have ha6 : acc6.val = acc5.val * 128 + i18.val := by
      rw [acc6_post]; exact u64_shl7_or_val acc5 i16 i18 i16_post1 (by omega) (by omega)
    have hd7 : i21.val = b7v % 128 := by rw [i21_post, u8_cast_u64_val, i20_post, u8_and_127_val, hb7]
    have ha7 : acc7.val = acc6.val * 128 + i21.val := by
      rw [acc7_post]; exact u64_shl7_or_val acc6 i19 i21 i19_post1 (by omega) (by omega)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega,
            fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ _ => ⟨_, rfl, by omega⟩, fun _ _ _ _ _ _ _ _ => by omega⟩
  · have hb0 : b0.val = b0v := by rw [congrArg UScalar.val b0_post, h0]
    have hb1 : b1.val = b1v := by rw [congrArg UScalar.val b1_post, h1]
    have hb2 : b2.val = b2v := by rw [congrArg UScalar.val b2_post, h2]
    have hb3 : b3.val = b3v := by rw [congrArg UScalar.val b3_post, h3]
    have hb4 : b4.val = b4v := by rw [congrArg UScalar.val b4_post, h4]
    have hb5 : b5.val = b5v := by rw [congrArg UScalar.val b5_post, h5]
    have hb6 : b6.val = b6v := by rw [congrArg UScalar.val b6_post, h6]
    have hb7 : b7.val = b7v := by rw [congrArg UScalar.val b7_post, h7]
    have hb8 : b8.val = b8v := by rw [congrArg UScalar.val b8_post, h8]
    have hge0 : 128 ≤ b0v := by rw [← hb0]; scalar_tac
    have hge1 : 128 ≤ b1v := by rw [← hb1]; scalar_tac
    have hge2 : 128 ≤ b2v := by rw [← hb2]; scalar_tac
    have hge3 : 128 ≤ b3v := by rw [← hb3]; scalar_tac
    have hge4 : 128 ≤ b4v := by rw [← hb4]; scalar_tac
    have hge5 : 128 ≤ b5v := by rw [← hb5]; scalar_tac
    have hge6 : 128 ≤ b6v := by rw [← hb6]; scalar_tac
    have hge7 : 128 ≤ b7v := by rw [← hb7]; scalar_tac
    have ha0 : acc0.val = b0v % 128 := by rw [acc0_post, u8_cast_u64_val, i_post, u8_and_127_val, hb0]
    have hd1 : i3.val = b1v % 128 := by rw [i3_post, u8_cast_u64_val, i2_post, u8_and_127_val, hb1]
    have ha1 : acc1.val = acc0.val * 128 + i3.val := by
      rw [acc1_post]; exact u64_shl7_or_val acc0 i1 i3 i1_post1 (by omega) (by omega)
    have hd2 : i6.val = b2v % 128 := by rw [i6_post, u8_cast_u64_val, i5_post, u8_and_127_val, hb2]
    have ha2 : acc2.val = acc1.val * 128 + i6.val := by
      rw [acc2_post]; exact u64_shl7_or_val acc1 i4 i6 i4_post1 (by omega) (by omega)
    have hd3 : i9.val = b3v % 128 := by rw [i9_post, u8_cast_u64_val, i8_post, u8_and_127_val, hb3]
    have ha3 : acc3.val = acc2.val * 128 + i9.val := by
      rw [acc3_post]; exact u64_shl7_or_val acc2 i7 i9 i7_post1 (by omega) (by omega)
    have hd4 : i12.val = b4v % 128 := by rw [i12_post, u8_cast_u64_val, i11_post, u8_and_127_val, hb4]
    have ha4 : acc4.val = acc3.val * 128 + i12.val := by
      rw [acc4_post]; exact u64_shl7_or_val acc3 i10 i12 i10_post1 (by omega) (by omega)
    have hd5 : i15.val = b5v % 128 := by rw [i15_post, u8_cast_u64_val, i14_post, u8_and_127_val, hb5]
    have ha5 : acc5.val = acc4.val * 128 + i15.val := by
      rw [acc5_post]; exact u64_shl7_or_val acc4 i13 i15 i13_post1 (by omega) (by omega)
    have hd6 : i18.val = b6v % 128 := by rw [i18_post, u8_cast_u64_val, i17_post, u8_and_127_val, hb6]
    have ha6 : acc6.val = acc5.val * 128 + i18.val := by
      rw [acc6_post]; exact u64_shl7_or_val acc5 i16 i18 i16_post1 (by omega) (by omega)
    have hd7 : i21.val = b7v % 128 := by rw [i21_post, u8_cast_u64_val, i20_post, u8_and_127_val, hb7]
    have ha7 : acc7.val = acc6.val * 128 + i21.val := by
      rw [acc7_post]; exact u64_shl7_or_val acc6 i19 i21 i19_post1 (by omega) (by omega)
    have hd8 : i23.val = b8v := by rw [i23_post, u8_cast_u64_val, hb8]
    have ha8 : acc8.val = acc7.val * 256 + i23.val := by
      rw [acc8_post]; exact u64_shl8_or_val acc7 i22 i23 i22_post1 (by omega) (by scalar_tac)
    refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
            fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega,
            fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ _ => by omega,
            fun _ _ _ _ _ _ _ _ => ⟨_, rfl, by omega⟩⟩

/-! ### Helper for indexing into updated 9-byte arrays -/

private def arr9_get (arr : Array Std.U8 9#usize) (j : Nat) (hj : j < 9) : Std.U8 :=
  (arr.to_slice.val)[j]'(by simp [Array.to_slice]; exact hj)

private theorem arr9_get_eq_slice (arr : Array Std.U8 9#usize) (j : Nat) (hj : j < 9)
    (h : j < arr.to_slice.val.length) :
    ((arr.to_slice.val)[j]'h) = arr9_get arr j hj := rfl

private theorem arr9_get_set_eq (arr : Array Std.U8 9#usize) (i : Std.Usize) (j : Nat)
    (x : Std.U8) (hj : j < 9) (heq : j = i.val) :
    arr9_get (arr.set i x) j hj = x := by
  unfold arr9_get
  subst heq
  simp [Array.to_slice]

private theorem arr9_get_set_ne (arr : Array Std.U8 9#usize) (i : Std.Usize) (j : Nat)
    (x : Std.U8) (hj : j < 9) (hne : j ≠ i.val) :
    arr9_get (arr.set i x) j hj = arr9_get arr j hj := by
  unfold arr9_get
  simp [Array.to_slice, hj, hne]

private theorem nat_add_128_mod (x : Nat) : (128 + x % 128) % 128 = x % 128 := by omega

private theorem nat_div_pow7_step (n k : Nat) :
    (n / 2^(k + 7)) * 128 + (n / 2^k) % 128 = n / 2^k := by
  have hpow : 2^(k + 7) = 2^k * 128 := by rw [Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (n / 2^k) 128
  omega

private theorem nat_div_pow8_step (n : Nat) :
    (n / 2^8) * 256 + n % 256 = n := by
  have := Nat.div_add_mod n 256
  omega

private theorem nat_reconstruct_7 (n : Nat) (hn : n ≤ 562949953421311) :
    (((((((128 + n / 2^42 % 128) % 128 * 128 + (128 + n / 2^35 % 128) % 128) * 128 +
      (128 + n / 2^28 % 128) % 128) * 128 + (128 + n / 2^21 % 128) % 128) * 128 +
      (128 + n / 2^14 % 128) % 128) * 128 + (128 + n / 2^7 % 128) % 128) * 128 + n % 128) = n := by
  simp only [nat_add_128_mod]
  have htop : n / 2^42 % 128 = n / 2^42 := Nat.mod_eq_of_lt (by omega)
  rw [htop]
  rw [nat_div_pow7_step n 35, nat_div_pow7_step n 28, nat_div_pow7_step n 21,
      nat_div_pow7_step n 14, nat_div_pow7_step n 7]
  have h0 := nat_div_pow7_step n 0
  simpa using h0

private theorem nat_reconstruct_8 (n : Nat) (hn : n ≤ 72057594037927935) :
    ((((((((128 + n / 2^49 % 128) % 128 * 128 + (128 + n / 2^42 % 128) % 128) * 128 +
      (128 + n / 2^35 % 128) % 128) * 128 + (128 + n / 2^28 % 128) % 128) * 128 +
      (128 + n / 2^21 % 128) % 128) * 128 + (128 + n / 2^14 % 128) % 128) * 128 +
      (128 + n / 2^7 % 128) % 128) * 128 + n % 128) = n := by
  simp only [nat_add_128_mod]
  have htop : n / 2^49 % 128 = n / 2^49 := Nat.mod_eq_of_lt (by omega)
  rw [htop]
  rw [nat_div_pow7_step n 42, nat_div_pow7_step n 35, nat_div_pow7_step n 28,
      nat_div_pow7_step n 21, nat_div_pow7_step n 14, nat_div_pow7_step n 7]
  have h0 := nat_div_pow7_step n 0
  simpa using h0

private theorem nat_reconstruct_9 (n : Nat) (hn : n < 2^64) :
    (((((((((128 + n / 2^57 % 128) % 128 * 128 + (128 + n / 2^50 % 128) % 128) * 128 +
      (128 + n / 2^43 % 128) % 128) * 128 + (128 + n / 2^36 % 128) % 128) * 128 +
      (128 + n / 2^29 % 128) % 128) * 128 + (128 + n / 2^22 % 128) % 128) * 128 +
      (128 + n / 2^15 % 128) % 128) * 128 + (128 + n / 2^8 % 128) % 128) * 256 + n % 256) = n := by
  simp only [nat_add_128_mod]
  have htop : n / 2^57 % 128 = n / 2^57 := Nat.mod_eq_of_lt (by omega)
  rw [htop]
  rw [nat_div_pow7_step n 50, nat_div_pow7_step n 43, nat_div_pow7_step n 36,
      nat_div_pow7_step n 29, nat_div_pow7_step n 22, nat_div_pow7_step n 15,
      nat_div_pow7_step n 8]
  exact nat_div_pow8_step n

/-! ### End-to-end Rust encode/decode round-trip theorem (for ALL `u64` values) -/

set_option maxHeartbeats 1200000 in
/-- End-to-end round-trip correctness directly on the Aeneas-translated Rust functions:
    For EVERY 64-bit unsigned integer `value : Std.U64` and arbitrary 9-byte buffer `out`,
    `encode_varint value out` produces `(n, out')` such that
    `decode_varint (Array.to_slice out')` succeeds with `Ok (value, n)`. -/
theorem rust_varint_roundtrip (value : Std.U64) (out : Array Std.U8 9#usize) :
    encode_varint value out ⦃ n out' =>
      decode_varint (Array.to_slice out') ⦃ r => r = core.result.Result.Ok (value, n) ⦄ ⦄ := by
  unfold encode_varint
  by_cases h1 : value ≤ 127#u64
  · simp only [h1, ↓reduceIte]; step*
    have hb0 : ((out1.to_slice.val)[0]'(by scalar_tac)).val = value.val := by
      rw [arr9_get_eq_slice out1 0 (by decide), out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
      rw [i_post, u64_cast_u8_val]
      have : value.val ≤ 127 := by scalar_tac
      omega
    have hdec := decode_varint_arr9_val out1 value.val _ _ _ _ _ _ _ _ hb0 rfl rfl rfl rfl rfl rfl rfl rfl
    exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨hcase1, _⟩ => by
      rcases hcase1 (by scalar_tac) with ⟨v, rfl, hv⟩
      rw [UScalar.eq_of_val_eq hv])
  · simp only [h1, ↓reduceIte]
    by_cases h2 : value ≤ 16383#u64
    · simp only [h2, ↓reduceIte]; step*
      have hb0 : ((out2.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
        rw [arr9_get_eq_slice out2 0 (by decide), out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
        rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
        rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 7 i i_post1
      have hb1 : ((out2.to_slice.val)[1]'(by scalar_tac)).val = value.val % 128 := by
        rw [arr9_get_eq_slice out2 1 (by decide), out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
        rw [i5_post, UScalar.eq_of_val_eq i4_post]; exact encode_last7_byte_val value
      have hdec := decode_varint_arr9_val out2 _ _ _ _ _ _ _ _ _ hb0 hb1 rfl rfl rfl rfl rfl rfl rfl
      exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, hcase2, _⟩ => by
        rcases hcase2 (by omega) (by omega) with ⟨v, rfl, hv⟩
        have hval : value.val ≤ 16383 := by scalar_tac
        have hv_eq : v = value := UScalar.eq_of_val_eq (by omega)
        rw [hv_eq])
    · simp only [h2, ↓reduceIte]
      by_cases h3 : value ≤ 2097151#u64
      · simp only [h3, ↓reduceIte]; step*
        have hb0 : ((out3.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
          rw [arr9_get_eq_slice out3 0 (by decide), out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
          rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
          rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
          rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 14 i i_post1
        have hb1 : ((out3.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
          rw [arr9_get_eq_slice out3 1 (by decide), out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
          rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
          rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 7 i4 i4_post1
        have hb2 : ((out3.to_slice.val)[2]'(by scalar_tac)).val = value.val % 128 := by
          rw [arr9_get_eq_slice out3 2 (by decide), out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
          rw [i9_post, UScalar.eq_of_val_eq i8_post]; exact encode_last7_byte_val value
        have hdec := decode_varint_arr9_val out3 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 rfl rfl rfl rfl rfl rfl
        exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, hcase3, _⟩ => by
          rcases hcase3 (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
          have hval : value.val ≤ 2097151 := by scalar_tac
          have hv_eq : v = value := UScalar.eq_of_val_eq (by omega)
          rw [hv_eq])
      · simp only [h3, ↓reduceIte]
        by_cases h4 : value ≤ 268435455#u64
        · simp only [h4, ↓reduceIte]; step*
          have hb0 : ((out4.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^21) % 128 := by
            rw [arr9_get_eq_slice out4 0 (by decide), out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
            rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
            rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
            rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
            rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 21 i i_post1
          have hb1 : ((out4.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
            rw [arr9_get_eq_slice out4 1 (by decide), out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
            rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
            rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
            rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 14 i4 i4_post1
          have hb2 : ((out4.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
            rw [arr9_get_eq_slice out4 2 (by decide), out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
            rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
            rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 7 i8 i8_post1
          have hb3 : ((out4.to_slice.val)[3]'(by scalar_tac)).val = value.val % 128 := by
            rw [arr9_get_eq_slice out4 3 (by decide), out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
            rw [i13_post, UScalar.eq_of_val_eq i12_post]; exact encode_last7_byte_val value
          have hdec := decode_varint_arr9_val out4 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 rfl rfl rfl rfl rfl
          exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, hcase4, _⟩ => by
            rcases hcase4 (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
            have hval : value.val ≤ 268435455 := by scalar_tac
            have hv_eq : v = value := UScalar.eq_of_val_eq (by omega)
            rw [hv_eq])
        · simp only [h4, ↓reduceIte]
          by_cases h5 : value ≤ 34359738367#u64
          · simp only [h5, ↓reduceIte]; step*
            have hb0 : ((out5.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^28) % 128 := by
              rw [arr9_get_eq_slice out5 0 (by decide), out5_post, arr9_get_set_ne _ 4#usize 0 _ (by decide) (by decide)]
              rw [out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
              rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
              rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
              rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
              rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 28 i i_post1
            have hb1 : ((out5.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^21) % 128 := by
              rw [arr9_get_eq_slice out5 1 (by decide), out5_post, arr9_get_set_ne _ 4#usize 1 _ (by decide) (by decide)]
              rw [out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
              rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
              rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
              rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 21 i4 i4_post1
            have hb2 : ((out5.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
              rw [arr9_get_eq_slice out5 2 (by decide), out5_post, arr9_get_set_ne _ 4#usize 2 _ (by decide) (by decide)]
              rw [out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
              rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
              rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 14 i8 i8_post1
            have hb3 : ((out5.to_slice.val)[3]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
              rw [arr9_get_eq_slice out5 3 (by decide), out5_post, arr9_get_set_ne _ 4#usize 3 _ (by decide) (by decide)]
              rw [out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
              rw [i15_post, i14_post, UScalar.eq_of_val_eq i13_post]; exact encode_cont_byte_val value 7 i12 i12_post1
            have hb4 : ((out5.to_slice.val)[4]'(by scalar_tac)).val = value.val % 128 := by
              rw [arr9_get_eq_slice out5 4 (by decide), out5_post, arr9_get_set_eq _ 4#usize 4 _ (by decide) (by decide)]
              rw [i17_post, UScalar.eq_of_val_eq i16_post]; exact encode_last7_byte_val value
            have hdec := decode_varint_arr9_val out5 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 rfl rfl rfl rfl
            exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, _, hcase5, _⟩ => by
              rcases hcase5 (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
              have hval : value.val ≤ 34359738367 := by scalar_tac
              have hv_eq : v = value := UScalar.eq_of_val_eq (by omega)
              rw [hv_eq])
          · simp only [h5, ↓reduceIte]
            by_cases h6 : value ≤ 4398046511103#u64
            · simp only [h6, ↓reduceIte]; step*
              have hb0 : ((out6.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^35) % 128 := by
                rw [arr9_get_eq_slice out6 0 (by decide), out6_post, arr9_get_set_ne _ 5#usize 0 _ (by decide) (by decide)]
                rw [out5_post, arr9_get_set_ne _ 4#usize 0 _ (by decide) (by decide)]
                rw [out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
                rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
                rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
                rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
                rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 35 i i_post1
              have hb1 : ((out6.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^28) % 128 := by
                rw [arr9_get_eq_slice out6 1 (by decide), out6_post, arr9_get_set_ne _ 5#usize 1 _ (by decide) (by decide)]
                rw [out5_post, arr9_get_set_ne _ 4#usize 1 _ (by decide) (by decide)]
                rw [out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
                rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
                rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
                rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 28 i4 i4_post1
              have hb2 : ((out6.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^21) % 128 := by
                rw [arr9_get_eq_slice out6 2 (by decide), out6_post, arr9_get_set_ne _ 5#usize 2 _ (by decide) (by decide)]
                rw [out5_post, arr9_get_set_ne _ 4#usize 2 _ (by decide) (by decide)]
                rw [out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
                rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
                rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 21 i8 i8_post1
              have hb3 : ((out6.to_slice.val)[3]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
                rw [arr9_get_eq_slice out6 3 (by decide), out6_post, arr9_get_set_ne _ 5#usize 3 _ (by decide) (by decide)]
                rw [out5_post, arr9_get_set_ne _ 4#usize 3 _ (by decide) (by decide)]
                rw [out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
                rw [i15_post, i14_post, UScalar.eq_of_val_eq i13_post]; exact encode_cont_byte_val value 14 i12 i12_post1
              have hb4 : ((out6.to_slice.val)[4]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
                rw [arr9_get_eq_slice out6 4 (by decide), out6_post, arr9_get_set_ne _ 5#usize 4 _ (by decide) (by decide)]
                rw [out5_post, arr9_get_set_eq _ 4#usize 4 _ (by decide) (by decide)]
                rw [i19_post, i18_post, UScalar.eq_of_val_eq i17_post]; exact encode_cont_byte_val value 7 i16 i16_post1
              have hb5 : ((out6.to_slice.val)[5]'(by scalar_tac)).val = value.val % 128 := by
                rw [arr9_get_eq_slice out6 5 (by decide), out6_post, arr9_get_set_eq _ 5#usize 5 _ (by decide) (by decide)]
                rw [i21_post, UScalar.eq_of_val_eq i20_post]; exact encode_last7_byte_val value
              have hdec := decode_varint_arr9_val out6 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hb5 rfl rfl rfl
              exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, _, _, hcase6, _⟩ => by
                rcases hcase6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
                have hval : value.val ≤ 4398046511103 := by scalar_tac
                have hv_eq : v = value := UScalar.eq_of_val_eq (by omega)
                rw [hv_eq])
            · simp only [h6, ↓reduceIte]
              by_cases h7 : value ≤ 562949953421311#u64
              · simp only [h7, ↓reduceIte]; step*
                have hb0 : ((out7.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^42) % 128 := by
                  rw [arr9_get_eq_slice out7 0 (by decide), out7_post, arr9_get_set_ne _ 6#usize 0 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_ne _ 5#usize 0 _ (by decide) (by decide)]
                  rw [out5_post, arr9_get_set_ne _ 4#usize 0 _ (by decide) (by decide)]
                  rw [out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
                  rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
                  rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
                  rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
                  rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 42 i i_post1
                have hb1 : ((out7.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^35) % 128 := by
                  rw [arr9_get_eq_slice out7 1 (by decide), out7_post, arr9_get_set_ne _ 6#usize 1 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_ne _ 5#usize 1 _ (by decide) (by decide)]
                  rw [out5_post, arr9_get_set_ne _ 4#usize 1 _ (by decide) (by decide)]
                  rw [out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
                  rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
                  rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
                  rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 35 i4 i4_post1
                have hb2 : ((out7.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^28) % 128 := by
                  rw [arr9_get_eq_slice out7 2 (by decide), out7_post, arr9_get_set_ne _ 6#usize 2 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_ne _ 5#usize 2 _ (by decide) (by decide)]
                  rw [out5_post, arr9_get_set_ne _ 4#usize 2 _ (by decide) (by decide)]
                  rw [out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
                  rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
                  rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 28 i8 i8_post1
                have hb3 : ((out7.to_slice.val)[3]'(by scalar_tac)).val = 128 + (value.val / 2^21) % 128 := by
                  rw [arr9_get_eq_slice out7 3 (by decide), out7_post, arr9_get_set_ne _ 6#usize 3 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_ne _ 5#usize 3 _ (by decide) (by decide)]
                  rw [out5_post, arr9_get_set_ne _ 4#usize 3 _ (by decide) (by decide)]
                  rw [out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
                  rw [i15_post, i14_post, UScalar.eq_of_val_eq i13_post]; exact encode_cont_byte_val value 21 i12 i12_post1
                have hb4 : ((out7.to_slice.val)[4]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
                  rw [arr9_get_eq_slice out7 4 (by decide), out7_post, arr9_get_set_ne _ 6#usize 4 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_ne _ 5#usize 4 _ (by decide) (by decide)]
                  rw [out5_post, arr9_get_set_eq _ 4#usize 4 _ (by decide) (by decide)]
                  rw [i19_post, i18_post, UScalar.eq_of_val_eq i17_post]; exact encode_cont_byte_val value 14 i16 i16_post1
                have hb5 : ((out7.to_slice.val)[5]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
                  rw [arr9_get_eq_slice out7 5 (by decide), out7_post, arr9_get_set_ne _ 6#usize 5 _ (by decide) (by decide)]
                  rw [out6_post, arr9_get_set_eq _ 5#usize 5 _ (by decide) (by decide)]
                  rw [i23_post, i22_post, UScalar.eq_of_val_eq i21_post]; exact encode_cont_byte_val value 7 i20 i20_post1
                have hb6 : ((out7.to_slice.val)[6]'(by scalar_tac)).val = value.val % 128 := by
                  rw [arr9_get_eq_slice out7 6 (by decide), out7_post, arr9_get_set_eq _ 6#usize 6 _ (by decide) (by decide)]
                  rw [i25_post, UScalar.eq_of_val_eq i24_post]; exact encode_last7_byte_val value
                have hdec := decode_varint_arr9_val out7 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hb5 hb6 rfl rfl
                exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, _, _, _, hcase7, _⟩ => by
                  rcases hcase7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
                  have hval : value.val ≤ 562949953421311 := by scalar_tac
                  have hv_eq : v = value := UScalar.eq_of_val_eq (hv.trans (nat_reconstruct_7 value.val hval))
                  rw [hv_eq])
              · simp only [h7, ↓reduceIte]
                by_cases h8 : value ≤ 72057594037927935#u64
                · simp only [h8, ↓reduceIte]; step*
                  have hb0 : ((out8.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^49) % 128 := by
                    rw [arr9_get_eq_slice out8 0 (by decide), out8_post, arr9_get_set_ne _ 7#usize 0 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 0 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 0 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 0 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
                    rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
                    rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
                    rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 49 i i_post1
                  have hb1 : ((out8.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^42) % 128 := by
                    rw [arr9_get_eq_slice out8 1 (by decide), out8_post, arr9_get_set_ne _ 7#usize 1 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 1 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 1 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 1 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
                    rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
                    rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 42 i4 i4_post1
                  have hb2 : ((out8.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^35) % 128 := by
                    rw [arr9_get_eq_slice out8 2 (by decide), out8_post, arr9_get_set_ne _ 7#usize 2 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 2 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 2 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 2 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
                    rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 35 i8 i8_post1
                  have hb3 : ((out8.to_slice.val)[3]'(by scalar_tac)).val = 128 + (value.val / 2^28) % 128 := by
                    rw [arr9_get_eq_slice out8 3 (by decide), out8_post, arr9_get_set_ne _ 7#usize 3 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 3 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 3 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 3 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
                    rw [i15_post, i14_post, UScalar.eq_of_val_eq i13_post]; exact encode_cont_byte_val value 28 i12 i12_post1
                  have hb4 : ((out8.to_slice.val)[4]'(by scalar_tac)).val = 128 + (value.val / 2^21) % 128 := by
                    rw [arr9_get_eq_slice out8 4 (by decide), out8_post, arr9_get_set_ne _ 7#usize 4 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 4 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 4 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_eq _ 4#usize 4 _ (by decide) (by decide)]
                    rw [i19_post, i18_post, UScalar.eq_of_val_eq i17_post]; exact encode_cont_byte_val value 21 i16 i16_post1
                  have hb5 : ((out8.to_slice.val)[5]'(by scalar_tac)).val = 128 + (value.val / 2^14) % 128 := by
                    rw [arr9_get_eq_slice out8 5 (by decide), out8_post, arr9_get_set_ne _ 7#usize 5 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 5 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_eq _ 5#usize 5 _ (by decide) (by decide)]
                    rw [i23_post, i22_post, UScalar.eq_of_val_eq i21_post]; exact encode_cont_byte_val value 14 i20 i20_post1
                  have hb6 : ((out8.to_slice.val)[6]'(by scalar_tac)).val = 128 + (value.val / 2^7) % 128 := by
                    rw [arr9_get_eq_slice out8 6 (by decide), out8_post, arr9_get_set_ne _ 7#usize 6 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_eq _ 6#usize 6 _ (by decide) (by decide)]
                    rw [i27_post, i26_post, UScalar.eq_of_val_eq i25_post]; exact encode_cont_byte_val value 7 i24 i24_post1
                  have hb7 : ((out8.to_slice.val)[7]'(by scalar_tac)).val = value.val % 128 := by
                    rw [arr9_get_eq_slice out8 7 (by decide), out8_post, arr9_get_set_eq _ 7#usize 7 _ (by decide) (by decide)]
                    rw [i29_post, UScalar.eq_of_val_eq i28_post]; exact encode_last7_byte_val value
                  have hdec := decode_varint_arr9_val out8 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 rfl
                  exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, _, _, _, _, hcase8, _⟩ => by
                    rcases hcase8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
                    have hval : value.val ≤ 72057594037927935 := by scalar_tac
                    have hv_eq : v = value := UScalar.eq_of_val_eq (hv.trans (nat_reconstruct_8 value.val hval))
                    rw [hv_eq])
                · simp only [h8, ↓reduceIte]; step*
                  have hb0 : ((out9.to_slice.val)[0]'(by scalar_tac)).val = 128 + (value.val / 2^57) % 128 := by
                    rw [arr9_get_eq_slice out9 0 (by decide), out9_post, arr9_get_set_ne _ 8#usize 0 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 0 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 0 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 0 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 0 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 0 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_ne _ 2#usize 0 _ (by decide) (by decide)]
                    rw [out2_post, arr9_get_set_ne _ 1#usize 0 _ (by decide) (by decide)]
                    rw [out1_post, arr9_get_set_eq _ 0#usize 0 _ (by decide) (by decide)]
                    rw [i3_post, i2_post, UScalar.eq_of_val_eq i1_post]; exact encode_cont_byte_val value 57 i i_post1
                  have hb1 : ((out9.to_slice.val)[1]'(by scalar_tac)).val = 128 + (value.val / 2^50) % 128 := by
                    rw [arr9_get_eq_slice out9 1 (by decide), out9_post, arr9_get_set_ne _ 8#usize 1 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 1 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 1 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 1 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 1 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 1 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_ne _ 2#usize 1 _ (by decide) (by decide)]
                    rw [out2_post, arr9_get_set_eq _ 1#usize 1 _ (by decide) (by decide)]
                    rw [i7_post, i6_post, UScalar.eq_of_val_eq i5_post]; exact encode_cont_byte_val value 50 i4 i4_post1
                  have hb2 : ((out9.to_slice.val)[2]'(by scalar_tac)).val = 128 + (value.val / 2^43) % 128 := by
                    rw [arr9_get_eq_slice out9 2 (by decide), out9_post, arr9_get_set_ne _ 8#usize 2 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 2 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 2 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 2 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 2 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_ne _ 3#usize 2 _ (by decide) (by decide)]
                    rw [out3_post, arr9_get_set_eq _ 2#usize 2 _ (by decide) (by decide)]
                    rw [i11_post, i10_post, UScalar.eq_of_val_eq i9_post]; exact encode_cont_byte_val value 43 i8 i8_post1
                  have hb3 : ((out9.to_slice.val)[3]'(by scalar_tac)).val = 128 + (value.val / 2^36) % 128 := by
                    rw [arr9_get_eq_slice out9 3 (by decide), out9_post, arr9_get_set_ne _ 8#usize 3 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 3 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 3 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 3 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_ne _ 4#usize 3 _ (by decide) (by decide)]
                    rw [out4_post, arr9_get_set_eq _ 3#usize 3 _ (by decide) (by decide)]
                    rw [i15_post, i14_post, UScalar.eq_of_val_eq i13_post]; exact encode_cont_byte_val value 36 i12 i12_post1
                  have hb4 : ((out9.to_slice.val)[4]'(by scalar_tac)).val = 128 + (value.val / 2^29) % 128 := by
                    rw [arr9_get_eq_slice out9 4 (by decide), out9_post, arr9_get_set_ne _ 8#usize 4 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 4 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 4 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_ne _ 5#usize 4 _ (by decide) (by decide)]
                    rw [out5_post, arr9_get_set_eq _ 4#usize 4 _ (by decide) (by decide)]
                    rw [i19_post, i18_post, UScalar.eq_of_val_eq i17_post]; exact encode_cont_byte_val value 29 i16 i16_post1
                  have hb5 : ((out9.to_slice.val)[5]'(by scalar_tac)).val = 128 + (value.val / 2^22) % 128 := by
                    rw [arr9_get_eq_slice out9 5 (by decide), out9_post, arr9_get_set_ne _ 8#usize 5 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 5 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_ne _ 6#usize 5 _ (by decide) (by decide)]
                    rw [out6_post, arr9_get_set_eq _ 5#usize 5 _ (by decide) (by decide)]
                    rw [i23_post, i22_post, UScalar.eq_of_val_eq i21_post]; exact encode_cont_byte_val value 22 i20 i20_post1
                  have hb6 : ((out9.to_slice.val)[6]'(by scalar_tac)).val = 128 + (value.val / 2^15) % 128 := by
                    rw [arr9_get_eq_slice out9 6 (by decide), out9_post, arr9_get_set_ne _ 8#usize 6 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_ne _ 7#usize 6 _ (by decide) (by decide)]
                    rw [out7_post, arr9_get_set_eq _ 6#usize 6 _ (by decide) (by decide)]
                    rw [i27_post, i26_post, UScalar.eq_of_val_eq i25_post]; exact encode_cont_byte_val value 15 i24 i24_post1
                  have hb7 : ((out9.to_slice.val)[7]'(by scalar_tac)).val = 128 + (value.val / 2^8) % 128 := by
                    rw [arr9_get_eq_slice out9 7 (by decide), out9_post, arr9_get_set_ne _ 8#usize 7 _ (by decide) (by decide)]
                    rw [out8_post, arr9_get_set_eq _ 7#usize 7 _ (by decide) (by decide)]
                    rw [i31_post, i30_post, UScalar.eq_of_val_eq i29_post]; exact encode_cont_byte_val value 8 i28 i28_post1
                  have hb8 : ((out9.to_slice.val)[8]'(by scalar_tac)).val = value.val % 256 := by
                    rw [arr9_get_eq_slice out9 8 (by decide), out9_post, arr9_get_set_eq _ 8#usize 8 _ (by decide) (by decide)]
                    rw [i33_post, UScalar.eq_of_val_eq i32_post]; exact encode_last8_byte_val value
                  have hdec := decode_varint_arr9_val out9 _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
                  exact Aeneas.Std.WP.spec_mono hdec (fun r ⟨_, _, _, _, _, _, _, _, hcase9⟩ => by
                    rcases hcase9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨v, rfl, hv⟩
                    have hlt : value.val < 2^64 := value.bv.isLt
                    have hv_eq : v = value := UScalar.eq_of_val_eq (hv.trans (nat_reconstruct_9 value.val hlt))
                    rw [hv_eq])

end VSqlite.Proofs.Varint
