/-
  Formal roundtrip proofs for SQLite3 record codecs (`Specs.Record` and
  Aeneas-translated `vsqlite_core.record.{encode_record, decode_record}`).
-/
import Proofs.Record.Encode

open Aeneas Aeneas.Std Result
open vsqlite_core vsqlite_core.record
open VSqlite.Specs VSqlite.Specs.Record
open VSqlite.Proofs.Varint (u8ToUInt8 u64ToUInt64)

namespace VSqlite.Proofs.Record

/-! ### Section 6: Abstract & Rust end-to-end record roundtrip proofs -/

private theorem specDecodeVarintAux_append (idx : Nat) (acc : UInt64)
    (bs rest : List UInt8) (v : UInt64) (n : Nat)
    (h : specDecodeVarintAux idx acc bs = some (v, n)) :
    specDecodeVarintAux idx acc (bs ++ rest) = some (v, n) := by
  induction bs generalizing idx acc with
  | nil => simp [specDecodeVarintAux] at h
  | cons b bs ih =>
    match idx with
    | 8 =>
      simpa [List.cons_append, specDecodeVarintAux] using h
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 =>
      simp only [List.cons_append, specDecodeVarintAux] at h ⊢
      by_cases hb : b < 128
      · simp only [hb, ↓reduceIte] at h ⊢; exact h
      · simp only [hb, ↓reduceIte] at h ⊢; exact ih _ _ h

private theorem specDecodeVarintAux_lt_n (idx : Nat) (acc : UInt64)
    (bs : List UInt8) (v : UInt64) (n : Nat)
    (h : specDecodeVarintAux idx acc bs = some (v, n)) :
    idx < n := by
  induction bs generalizing idx acc with
  | nil => simp [specDecodeVarintAux] at h
  | cons b bs ih =>
    match idx with
    | 8 => simp [specDecodeVarintAux] at h; rcases h with ⟨_, rfl⟩; omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 =>
      simp only [specDecodeVarintAux] at h
      by_cases hb : b < 128
      · simp only [hb, ↓reduceIte] at h; cases h; omega
      · simp only [hb, ↓reduceIte] at h; have := ih _ _ h; omega

private theorem specDecodeVarintAux_take (idx : Nat) (acc : UInt64)
    (bs : List UInt8) (v : UInt64) (n : Nat)
    (h : specDecodeVarintAux idx acc bs = some (v, n)) :
    specDecodeVarintAux idx acc (bs.take (n - idx)) = some (v, n) := by
  induction bs generalizing idx acc with
  | nil => simp [specDecodeVarintAux] at h
  | cons b bs ih =>
    by_cases hidx8 : idx = 8
    · subst hidx8
      simp only [specDecodeVarintAux] at h
      cases h
      simp [specDecodeVarintAux]
    · have hunfold : ∀ l, specDecodeVarintAux idx acc (b :: l) =
          let next := (acc <<< 7) ||| (b &&& 0x7f).toUInt64
          if b < 0x80 then some (next, idx + 1)
          else specDecodeVarintAux (idx + 1) next l := by
        intro l
        match idx, hidx8 with
        | 8, h8 => exact absurd rfl h8
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | _ + 9, _ => rfl
      rw [hunfold bs] at h
      dsimp only at h
      by_cases hb : b < 0x80
      · simp only [hb, ↓reduceIte] at h
        cases h
        have hsub : idx + 1 - idx = 1 := by omega
        rw [hsub, List.take_succ_cons, List.take_zero, hunfold []]
        simp [hb]
      · simp only [hb, ↓reduceIte] at h
        have hrec := ih _ _ h
        have hgt := specDecodeVarintAux_lt_n _ _ bs v n h
        have hpos : n - idx = (n - (idx + 1)) + 1 := by omega
        rw [hpos, List.take_succ_cons, hunfold]
        simp only [hb, ↓reduceIte]
        exact hrec

/-- Decoding a canonically encoded varint followed by arbitrary trailing bytes recovers `(v, len)`. -/
theorem specDecodeVarint_encode_append (v : UInt64) (rest : List UInt8) :
    specDecodeVarint (specEncodeVarint v ++ rest) = some (v, (specEncodeVarint v).length) := by
  have h1 : specDecodeVarint (specEncodeVarint v) = some (v, (specEncodeVarint v).length) := by
    let val : Std.U64 := UScalar.mk v.toBitVec
    have hv_eq : u64ToUInt64 val = v := rfl
    have hrt := VSqlite.Proofs.Varint.rust_varint_roundtrip val (Array.repeat 9#usize 0#u8)
    have henc := VSqlite.Proofs.Varint.encode_varint_refines_spec val (Array.repeat 9#usize 0#u8)
    rcases returns_of_spec henc with ⟨⟨n, out'⟩, hrun⟩
    rw [hrun, WP.spec_ok] at hrt henc
    dsimp only [WP.uncurry'] at hrt
    rcases henc with ⟨hn_len, hbytes⟩
    rw [hv_eq] at hn_len hbytes
    have hdec := VSqlite.Proofs.Varint.decode_varint_refines_spec out'.to_slice
    rcases returns_of_spec hdec with ⟨r, hdec_run⟩
    rw [hdec_run, WP.spec_ok] at hrt hdec
    rw [hrt] at hdec
    cases hspec : specDecodeVarint (out'.to_slice.val.map u8ToUInt8) with
    | none =>
      rw [hspec] at hdec
      cases hdec
    | some p =>
      rcases p with ⟨v', n'⟩
      rw [hspec] at hdec
      rcases hdec with ⟨v_u64, n_u, heq, hv', hn'⟩
      cases heq
      have hv_v' : v' = v := by rw [← hv', hv_eq]
      have hn_n' : n' = (specEncodeVarint v).length := by rw [← hn', hn_len]
      rw [hv_v', hn_n'] at hspec
      have hts : out'.to_slice.val = out'.val := by simp [Array.to_slice]
      rw [hts] at hspec
      have htake := specDecodeVarintAux_take 0 0 (out'.val.map u8ToUInt8) v (specEncodeVarint v).length hspec
      simp only [Nat.sub_zero, ← List.map_take] at htake
      rw [← hn_len] at htake
      rw [hbytes, hn_len] at htake
      exact htake
  exact specDecodeVarintAux_append 0 0 (specEncodeVarint v) rest v (specEncodeVarint v).length h1

private theorem foldl_step_getLsbD (acc : UInt64) (b : UInt8) (j : Nat) (hj : j < 64) :
    ((acc <<< 8) ||| b.toUInt64).toBitVec.getLsbD j =
      if j < 8 then b.toBitVec.getLsbD j else acc.toBitVec.getLsbD (j - 8) := by
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  change ((acc.toBitVec <<< ((8 : UInt64).toBitVec % 64).toNat).getLsbD j ||
    (b.toBitVec.setWidth 64).getLsbD j) = _
  have hmod : ((8 : UInt64).toBitVec % 64).toNat = 8 := by decide
  rw [hmod, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hj8 : j < 8
  · simp [hj, hj8]
  · simp [hj, hj8, show 8 ≤ j by omega]

private theorem u64_shr_toUInt8_getLsbD (bits s : UInt64) (k : Nat) (hsk : s.toNat = k)
    (hk : k < 64) (j : Nat) (hj : j < 8) :
    ((bits >>> s).toUInt8).toBitVec.getLsbD j = bits.toBitVec.getLsbD (k + j) := by
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
  simp only [hj, decide_true, Bool.true_and, UInt64.toBitVec_shiftRight]
  change (bits.toBitVec >>> (s.toBitVec % 64).toNat).getLsbD j = _
  rw [BitVec.getLsbD_ushiftRight]
  congr 1
  have hs : s.toBitVec.toNat = k := hsk
  simp [BitVec.toNat_umod, hs, Nat.mod_eq_of_lt hk]

private theorem u64_toUInt8_getLsbD (bits : UInt64) (j : Nat) (hj : j < 8) :
    bits.toUInt8.toBitVec.getLsbD j = bits.toBitVec.getLsbD j := by
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
  simp [hj]

private theorem unsignedBE_u64ToBE (bits : UInt64) :
    decodeValue.unsignedBE (u64ToBE bits) = bits := by
  unfold decodeValue.unsignedBE u64ToBE
  simp only [List.foldl_cons, List.foldl_nil]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [foldl_step_getLsbD _ _ j hj]
  by_cases c0 : j < 8
  · simp only [c0, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
  · simp only [c0, ↓reduceIte]
    rw [foldl_step_getLsbD _ _ (j - 8) (by omega)]
    by_cases c1 : j < 16
    · simp only [show j - 8 < 8 by omega, ↓reduceIte]
      rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) (j - 8) (by omega)]; congr 1; omega
    · simp only [show ¬(j - 8 < 8) by omega, ↓reduceIte]
      rw [foldl_step_getLsbD _ _ (j - 8 - 8) (by omega)]
      by_cases c2 : j < 24
      · simp only [show j - 8 - 8 < 8 by omega, ↓reduceIte]
        rw [u64_shr_toUInt8_getLsbD bits 16 16 rfl (by omega) (j - 8 - 8) (by omega)]; congr 1; omega
      · simp only [show ¬(j - 8 - 8 < 8) by omega, ↓reduceIte]
        rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8) (by omega)]
        by_cases c3 : j < 32
        · simp only [show j - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
          rw [u64_shr_toUInt8_getLsbD bits 24 24 rfl (by omega) (j - 8 - 8 - 8) (by omega)]; congr 1; omega
        · simp only [show ¬(j - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
          rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8) (by omega)]
          by_cases c4 : j < 40
          · simp only [show j - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
            rw [u64_shr_toUInt8_getLsbD bits 32 32 rfl (by omega) (j - 8 - 8 - 8 - 8) (by omega)]; congr 1; omega
          · simp only [show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
            rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8 - 8) (by omega)]
            by_cases c5 : j < 48
            · simp only [show j - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
              rw [u64_shr_toUInt8_getLsbD bits 40 40 rfl (by omega) (j - 8 - 8 - 8 - 8 - 8) (by omega)]; congr 1; omega
            · simp only [show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
              rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]
              by_cases c6 : j < 56
              · simp only [show j - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                rw [u64_shr_toUInt8_getLsbD bits 48 48 rfl (by omega) (j - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]; congr 1; omega
              · simp only [show ¬(j - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]
                simp only [show j - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                rw [u64_shr_toUInt8_getLsbD bits 56 56 rfl (by omega) (j - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]
                congr 1; omega

private theorem high_bits_eq_sign_of_toInt_bounds (x : BitVec 64) (w : Nat) (hw : 1 ≤ w) (hw64 : w < 64)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt) (hhi : x.toInt ≤ ((2 ^ (w - 1) : Nat) : Int) - 1)
    (j : Nat) (hj1 : w ≤ j) (hj2 : j < 64) :
    x.getLsbD j = x.getLsbD (w - 1) := by
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt64 : x.toNat < 2 ^ 64 := x.isLt
  have hpow_le : 2 ^ (w - 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hneg : 2 * x.toNat < 2 ^ 64
  · simp only [hneg, ↓reduceIte] at htoInt
    have hlt_half : x.toNat < 2 ^ (w - 1) := by omega
    have h1 : x.getLsbD j = false := by
      have hpow_j : 2 ^ (w - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_half hpow_j)]
    have h2 : x.getLsbD (w - 1) = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt_half]
    rw [h1, h2]
  · simp only [hneg, ↓reduceIte] at htoInt
    have hge : 2 ^ 64 - 2 ^ (w - 1) ≤ x.toNat := by omega
    have hbit_true : ∀ k, w - 1 ≤ k → k < 64 → x.toNat.testBit k = true := by
      intro k hk1 hk2
      have hpow_k : 2 ^ (w - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      have hdiv_eq : x.toNat / 2 ^ k = 2 ^ (64 - k) - 1 := by
        have hmul : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
        have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
        have hpos_rem : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
        have hlb : (2 ^ (64 - k) - 1) * 2 ^ k ≤ x.toNat := by
          rw [Nat.mul_comm, Nat.mul_sub_left_distrib, hmul, Nat.mul_one]; omega
        have hub : x.toNat < (2 ^ (64 - k) - 1).succ * 2 ^ k := by
          rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos_rem, Nat.mul_comm, hmul]; exact hlt64
        exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos_k).mpr hub))
          ((Nat.le_div_iff_mul_le hpos_k).mpr hlb)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]
      have h2m : 2 ^ (64 - k) = 2 * 2 ^ (64 - k - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      have hpos2 : 1 ≤ 2 ^ (64 - k - 1) := Nat.one_le_two_pow
      have hodd : (2 ^ (64 - k) - 1) % 2 = 1 := by omega
      simp; omega
    simp only [BitVec.getLsbD]
    rw [hbit_true j (by omega) hj2, hbit_true (w - 1) (le_refl _) (by omega)]

private theorem signExtendBE_drop_u64ToBE (bits : UInt64) (k : Nat)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6)
    (hlo : -((2 ^ (8 * k - 1) : Nat) : Int) ≤ bits.toBitVec.toInt)
    (hhi : bits.toBitVec.toInt ≤ ((2 ^ (8 * k - 1) : Nat) : Int) - 1) :
    decodeValue.signExtendBE ((u64ToBE bits).drop (8 - k)) = bits := by
  have hhigh := high_bits_eq_sign_of_toInt_bounds bits.toBitVec (8 * k) (by omega) (by omega) hlo hhi
  have hhead_sign : ((((u64ToBE bits).drop (8 - k)).headD 0 &&& 0x80) = 0) ↔
      (bits.toBitVec.getLsbD (8 * k - 1) = false) := by
    have hbyte_msb : ∀ (b : UInt8), (b &&& 0x80 = 0) ↔ b.toBitVec.getLsbD 7 = false := by
      intro b
      constructor
      · intro hb
        have := congrArg (fun u : UInt8 => u.toBitVec.getLsbD 7) hb
        simpa [UInt8.toBitVec_and, BitVec.getLsbD_and] using this
      · intro hb
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro m hm
        have hmask : ∀ i < 7, (128#8).getLsbD i = false := by decide
        by_cases hm7 : m = 7
        · subst hm7
          rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hb]; rfl
        · rw [UInt8.toBitVec_and, BitVec.getLsbD_and]
          change (b.toBitVec.getLsbD m && (128#8).getLsbD m) = (0#8).getLsbD m
          rw [hmask m (by omega)]; simp
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · simp only [u64ToBE, List.drop_succ_cons, List.drop_zero, List.headD_cons, hbyte_msb]
      rw [u64_toUInt8_getLsbD bits 7 (by omega)]
    · simp only [u64ToBE, List.drop_succ_cons, List.drop_zero, List.headD_cons, hbyte_msb]
      rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) 7 (by omega)]
    · simp only [u64ToBE, List.drop_succ_cons, List.drop_zero, List.headD_cons, hbyte_msb]
      rw [u64_shr_toUInt8_getLsbD bits 16 16 rfl (by omega) 7 (by omega)]
    · simp only [u64ToBE, List.drop_succ_cons, List.drop_zero, List.headD_cons, hbyte_msb]
      rw [u64_shr_toUInt8_getLsbD bits 24 24 rfl (by omega) 7 (by omega)]
    · simp only [u64ToBE, List.drop_succ_cons, List.drop_zero, List.headD_cons, hbyte_msb]
      rw [u64_shr_toUInt8_getLsbD bits 40 40 rfl (by omega) 7 (by omega)]
  have hlen : ((u64ToBE bits).drop (8 - k)).length = k := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hu_bit : ∀ j < 64,
      (decodeValue.unsignedBE ((u64ToBE bits).drop (8 - k))).toBitVec.getLsbD j =
        if j < 8 * k then bits.toBitVec.getLsbD j else false := by
    intro j hj
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · -- k = 1
      unfold decodeValue.unsignedBE u64ToBE
      simp only [List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
      rw [foldl_step_getLsbD _ _ j hj]
      by_cases c0 : j < 8
      · simp only [c0, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
      · simp [c0]
    · -- k = 2
      unfold decodeValue.unsignedBE u64ToBE
      simp only [List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
      rw [foldl_step_getLsbD _ _ j hj]
      by_cases c0 : j < 8
      · simp only [c0, show j < 16 by omega, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
      · simp only [c0, ↓reduceIte]
        rw [foldl_step_getLsbD _ _ (j - 8) (by omega)]
        by_cases c1 : j < 16
        · simp only [c1, show j - 8 < 8 by omega, ↓reduceIte]
          rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) (j - 8) (by omega)]; congr 1; omega
        · simp [c1, show ¬(j - 8 < 8) by omega]
    · -- k = 3
      unfold decodeValue.unsignedBE u64ToBE
      simp only [List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
      rw [foldl_step_getLsbD _ _ j hj]
      by_cases c0 : j < 8
      · simp only [c0, show j < 24 by omega, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
      · simp only [c0, ↓reduceIte]
        rw [foldl_step_getLsbD _ _ (j - 8) (by omega)]
        by_cases c1 : j < 16
        · simp only [show j < 24 by omega, show j - 8 < 8 by omega, ↓reduceIte]
          rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) (j - 8) (by omega)]; congr 1; omega
        · simp only [show ¬(j - 8 < 8) by omega, ↓reduceIte]
          rw [foldl_step_getLsbD _ _ (j - 8 - 8) (by omega)]
          by_cases c2 : j < 24
          · simp only [c2, show j - 8 - 8 < 8 by omega, ↓reduceIte]
            rw [u64_shr_toUInt8_getLsbD bits 16 16 rfl (by omega) (j - 8 - 8) (by omega)]; congr 1; omega
          · simp [c2, show ¬(j - 8 - 8 < 8) by omega]
    · -- k = 4
      unfold decodeValue.unsignedBE u64ToBE
      simp only [List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
      rw [foldl_step_getLsbD _ _ j hj]
      by_cases c0 : j < 8
      · simp only [c0, show j < 32 by omega, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
      · simp only [c0, ↓reduceIte]
        rw [foldl_step_getLsbD _ _ (j - 8) (by omega)]
        by_cases c1 : j < 16
        · simp only [show j < 32 by omega, show j - 8 < 8 by omega, ↓reduceIte]
          rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) (j - 8) (by omega)]; congr 1; omega
        · simp only [show ¬(j - 8 < 8) by omega, ↓reduceIte]
          rw [foldl_step_getLsbD _ _ (j - 8 - 8) (by omega)]
          by_cases c2 : j < 24
          · simp only [show j < 32 by omega, show j - 8 - 8 < 8 by omega, ↓reduceIte]
            rw [u64_shr_toUInt8_getLsbD bits 16 16 rfl (by omega) (j - 8 - 8) (by omega)]; congr 1; omega
          · simp only [show ¬(j - 8 - 8 < 8) by omega, ↓reduceIte]
            rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8) (by omega)]
            by_cases c3 : j < 32
            · simp only [c3, show j - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
              rw [u64_shr_toUInt8_getLsbD bits 24 24 rfl (by omega) (j - 8 - 8 - 8) (by omega)]; congr 1; omega
            · simp [c3, show ¬(j - 8 - 8 - 8 < 8) by omega]
    · -- k = 6
      unfold decodeValue.unsignedBE u64ToBE
      simp only [List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
      rw [foldl_step_getLsbD _ _ j hj]
      by_cases c0 : j < 8
      · simp only [c0, show j < 48 by omega, ↓reduceIte]; exact u64_toUInt8_getLsbD bits j c0
      · simp only [c0, ↓reduceIte]
        rw [foldl_step_getLsbD _ _ (j - 8) (by omega)]
        by_cases c1 : j < 16
        · simp only [show j < 48 by omega, show j - 8 < 8 by omega, ↓reduceIte]
          rw [u64_shr_toUInt8_getLsbD bits 8 8 rfl (by omega) (j - 8) (by omega)]; congr 1; omega
        · simp only [show ¬(j - 8 < 8) by omega, ↓reduceIte]
          rw [foldl_step_getLsbD _ _ (j - 8 - 8) (by omega)]
          by_cases c2 : j < 24
          · simp only [show j < 48 by omega, show j - 8 - 8 < 8 by omega, ↓reduceIte]
            rw [u64_shr_toUInt8_getLsbD bits 16 16 rfl (by omega) (j - 8 - 8) (by omega)]; congr 1; omega
          · simp only [show ¬(j - 8 - 8 < 8) by omega, ↓reduceIte]
            rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8) (by omega)]
            by_cases c3 : j < 32
            · simp only [show j < 48 by omega, show j - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
              rw [u64_shr_toUInt8_getLsbD bits 24 24 rfl (by omega) (j - 8 - 8 - 8) (by omega)]; congr 1; omega
            · simp only [show ¬(j - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
              rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8) (by omega)]
              by_cases c4 : j < 40
              · simp only [show j < 48 by omega, show j - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                rw [u64_shr_toUInt8_getLsbD bits 32 32 rfl (by omega) (j - 8 - 8 - 8 - 8) (by omega)]; congr 1; omega
              · simp only [show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                rw [foldl_step_getLsbD _ _ (j - 8 - 8 - 8 - 8 - 8) (by omega)]
                by_cases c5 : j < 48
                · simp only [c5, show j - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                  rw [u64_shr_toUInt8_getLsbD bits 40 40 rfl (by omega) (j - 8 - 8 - 8 - 8 - 8) (by omega)]; congr 1; omega
                · simp [c5, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega]
  unfold decodeValue.signExtendBE
  rw [hlen]
  have hlt8 : ¬(k ≥ 8) := by omega
  by_cases hsign : bits.toBitVec.getLsbD (8 * k - 1) = false
  · have hcond : k ≥ 8 ∨ ((u64ToBE bits).drop (8 - k)).headD 0 &&& 0x80 = 0 :=
      Or.inr (hhead_sign.mpr hsign)
    simp only [hcond, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hu_bit j hj]
    split
    · rfl
    · rename_i hge; rw [hhigh j (by omega) hj, hsign]
  · have hsign_t : bits.toBitVec.getLsbD (8 * k - 1) = true := by
      cases h : bits.toBitVec.getLsbD (8 * k - 1) <;> simp_all
    have hcond : ¬(k ≥ 8 ∨ ((u64ToBE bits).drop (8 - k)).headD 0 &&& 0x80 = 0) := by
      intro hc; rcases hc with h8 | h0
      · exact hlt8 h8
      · exact hsign (hhead_sign.mp h0)
    simp only [hcond, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hu_bit j hj]
    have hmask : ((UInt64.ofInt (-1) <<< UInt64.ofNat (8 * k)).toBitVec).getLsbD j =
        decide (8 * k ≤ j) := by
      rw [UInt64.toBitVec_shiftLeft]
      change ((UInt64.ofInt (-1)).toBitVec <<< ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat).getLsbD j = _
      rw [BitVec.getLsbD_shiftLeft]
      have hmod : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
        simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (show 8 * k < 64 by omega)]
      have hm1 : (UInt64.ofInt (-1)).toBitVec = BitVec.allOnes 64 := by decide
      rw [hmod, hm1, BitVec.getLsbD_allOnes]
      by_cases hge : 8 * k ≤ j
      · simp [hj, hge, show j - 8 * k < 64 by omega]
      · simp [hj, hge]
    rw [hmask]
    by_cases hlt : j < 8 * k
    · simp [hlt, show ¬(8 * k ≤ j) by omega]
    · simp [hlt, show 8 * k ≤ j by omega, hhigh j (by omega) hj, hsign_t]

/-- Single-value roundtrip: decoding `v.serialType` from `v.payload ++ rest` yields `(v, rest)`. -/
theorem decodeValue_encode_payload (v : Value) (hfit : fitsSerialType v = true) (rest : List UInt8) :
    decodeValue v.serialType.toNat (v.payload ++ rest) = some (v, rest) := by
  have hsc := serialContentSize_value_serialType v hfit
  unfold decodeValue
  rw [hsc]
  have hle : ¬(v.payload.length > (v.payload ++ rest).length) := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]
  cases v with
  | null =>
    simp [Value.serialType]
  | real bits =>
    simp only [Value.serialType, Value.payload]
    change (if (7 : Nat) = 0 then _ else if 1 ≤ (7 : Nat) ∧ (7 : Nat) ≤ 6 then _
      else if (7 : Nat) = 7 then some (Value.real (decodeValue.unsignedBE (u64ToBE bits)), rest)
      else _) = _
    simp [unsignedBE_u64ToBE]
  | blob bs =>
    simp only [fitsSerialType, decide_eq_true_eq] at hfit
    have hnat : (Value.blob bs).serialType.toNat = 12 + 2 * bs.length := by
      simp only [Value.serialType]
      change (12 + (2 * (bs.length % 2^64)) % 2^64) % 2^64 = 12 + 2 * bs.length
      omega
    rw [hnat]
    simp only [Value.payload, show ¬(12 + 2 * bs.length = 0) by omega,
      show ¬(1 ≤ 12 + 2 * bs.length ∧ 12 + 2 * bs.length ≤ 6) by omega,
      show ¬(12 + 2 * bs.length = 7) by omega, show ¬(12 + 2 * bs.length = 8) by omega,
      show ¬(12 + 2 * bs.length = 9) by omega, show (12 + 2 * bs.length) % 2 = 0 by omega,
      ↓reduceIte]
  | text bs =>
    simp only [fitsSerialType, decide_eq_true_eq] at hfit
    have hnat : (Value.text bs).serialType.toNat = 13 + 2 * bs.length := by
      simp only [Value.serialType]
      change (13 + (2 * (bs.length % 2^64)) % 2^64) % 2^64 = 13 + 2 * bs.length
      omega
    rw [hnat]
    simp only [Value.payload, show ¬(13 + 2 * bs.length = 0) by omega,
      show ¬(1 ≤ 13 + 2 * bs.length ∧ 13 + 2 * bs.length ≤ 6) by omega,
      show ¬(13 + 2 * bs.length = 7) by omega, show ¬(13 + 2 * bs.length = 8) by omega,
      show ¬(13 + 2 * bs.length = 9) by omega, show ¬((13 + 2 * bs.length) % 2 = 0) by omega,
      ↓reduceIte]
  | integer bits =>
    have hst_nat : (Value.integer bits).serialType.toNat = integerSerialType bits := by
      simp only [Value.serialType]
      have hlt : integerSerialType bits < 2^64 := by
        have := integerSerialType_cases bits; omega
      change integerSerialType bits % 2^64 = integerSerialType bits
      exact Nat.mod_eq_of_lt hlt
    rw [hst_nat]
    by_cases h0 : signedBits bits = 0
    · have hst : integerSerialType bits = 8 := by unfold integerSerialType; simp [h0]
      rw [hst]
      simp only [show ¬(8 = 0) by omega, show ¬(1 ≤ 8 ∧ 8 ≤ 6) by omega,
        show ¬(8 = 7) by omega, ↓reduceIte]
      have hbits : bits = 0 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have := BitVec.toInt_eq_toNat_cond bits.toBitVec
        unfold signedBits at h0
        change bits.toBitVec.toNat = 0
        split at this <;> omega
      subst hbits; rfl
    · by_cases h1 : signedBits bits = 1
      · have hst : integerSerialType bits = 9 := by unfold integerSerialType; simp [h1]
        rw [hst]
        simp only [show ¬(9 = 0) by omega, show ¬(1 ≤ 9 ∧ 9 ≤ 6) by omega,
          show ¬(9 = 7) by omega, show ¬(9 = 8) by omega, ↓reduceIte]
        have hbits : bits = 1 := by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have := BitVec.toInt_eq_toNat_cond bits.toBitVec
          unfold signedBits at h1
          change bits.toBitVec.toNat = 1
          split at this <;> omega
        subst hbits; rfl
      · by_cases h2 : -128 ≤ signedBits bits ∧ signedBits bits ≤ 127
        · have hst : integerSerialType bits = 1 := by unfold integerSerialType; simp [h0, h1, h2]
          rw [hst]
          simp only [show ¬(1 = 0) by omega, show 1 ≤ 1 ∧ 1 ≤ 6 by omega, and_self, ↓reduceIte,
            Value.payload, hst]
          have hpay : [bits.toUInt8] = (u64ToBE bits).drop 7 := rfl
          rw [hpay, signExtendBE_drop_u64ToBE bits 1 (Or.inl rfl) (by unfold signedBits at h2; omega)
            (by unfold signedBits at h2; omega)]
        · by_cases h3 : -32768 ≤ signedBits bits ∧ signedBits bits ≤ 32767
          · have hst : integerSerialType bits = 2 := by unfold integerSerialType; simp [h0, h1, h2, h3]
            rw [hst]
            simp only [show ¬(2 = 0) by omega, show 1 ≤ 2 ∧ 2 ≤ 6 by omega, and_self, ↓reduceIte,
              Value.payload, hst]
            rw [signExtendBE_drop_u64ToBE bits 2 (Or.inr (Or.inl rfl)) (by unfold signedBits at h3; omega)
              (by unfold signedBits at h3; omega)]
          · by_cases h4 : -8388608 ≤ signedBits bits ∧ signedBits bits ≤ 8388607
            · have hst : integerSerialType bits = 3 := by unfold integerSerialType; simp [h0, h1, h2, h3, h4]
              rw [hst]
              simp only [show ¬(3 = 0) by omega, show 1 ≤ 3 ∧ 3 ≤ 6 by omega, and_self, ↓reduceIte,
                Value.payload, hst]
              rw [signExtendBE_drop_u64ToBE bits 3 (Or.inr (Or.inr (Or.inl rfl)))
                (by unfold signedBits at h4; omega) (by unfold signedBits at h4; omega)]
            · by_cases h5 : -2147483648 ≤ signedBits bits ∧ signedBits bits ≤ 2147483647
              · have hst : integerSerialType bits = 4 := by
                  unfold integerSerialType; simp [h0, h1, h2, h3, h4, h5]
                rw [hst]
                simp only [show ¬(4 = 0) by omega, show 1 ≤ 4 ∧ 4 ≤ 6 by omega, and_self, ↓reduceIte,
                  Value.payload, hst]
                rw [signExtendBE_drop_u64ToBE bits 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  (by unfold signedBits at h5; omega) (by unfold signedBits at h5; omega)]
              · by_cases h6 : -140737488355328 ≤ signedBits bits ∧ signedBits bits ≤ 140737488355327
                · have hst : integerSerialType bits = 5 := by
                    unfold integerSerialType; simp [h0, h1, h2, h3, h4, h5, h6]
                  rw [hst]
                  simp only [show ¬(5 = 0) by omega, show 1 ≤ 5 ∧ 5 ≤ 6 by omega, and_self, ↓reduceIte,
                    Value.payload, hst]
                  rw [signExtendBE_drop_u64ToBE bits 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                    (by unfold signedBits at h6; omega) (by unfold signedBits at h6; omega)]
                · have hst : integerSerialType bits = 6 := by
                    unfold integerSerialType; simp [h0, h1, h2, h3, h4, h5, h6]
                  rw [hst]
                  simp only [show ¬(6 = 0) by omega, show 1 ≤ 6 ∧ 6 ≤ 6 by omega, ↓reduceIte,
                    Value.payload, hst, decodeValue.signExtendBE]
                  have hlen8 : (u64ToBE bits).length = 8 := rfl
                  simp [hlen8, unsignedBE_u64ToBE]

/-- Multi-value header + payload roundtrip for `decodeValues`. -/
theorem decodeValues_encode_append (vs : List Value)
    (hfit : ∀ v ∈ vs, fitsSerialType v = true) (acc : List Value) :
    decodeValues (serialsBytes vs) (payloadBytes vs) acc = some (acc.reverse ++ vs, []) := by
  induction vs generalizing acc with
  | nil =>
    simp [serialsBytes, payloadBytes, decodeValues]
  | cons v vs ih =>
    have hfit_v : fitsSerialType v = true := hfit v (by simp)
    have hfit_vs : ∀ w ∈ vs, fitsSerialType w = true := fun w hw => hfit w (by simp [hw])
    have hne : (specEncodeVarint v.serialType).length ≥ 1 := by
      rw [specEncodeVarint_length_eq]; unfold varintEncodedLen; repeat (split <;> try omega)
    have hser_cons : serialsBytes (v :: vs) = specEncodeVarint v.serialType ++ serialsBytes vs := rfl
    have hpay_cons : payloadBytes (v :: vs) = v.payload ++ payloadBytes vs := rfl
    have hser_ne : serialsBytes (v :: vs) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [hser_cons, List.length_append] at this
      change (specEncodeVarint v.serialType).length + (serialsBytes vs).length = 0 at this
      omega
    cases hhdr : serialsBytes (v :: vs) with
    | nil => exact absurd hhdr hser_ne
    | cons b bs =>
      rw [decodeValues]
      · rw [← hhdr, hser_cons, hpay_cons, specDecodeVarint_encode_append]
        have hused_ok : ¬((specEncodeVarint v.serialType).length = 0 ∨
            (specEncodeVarint v.serialType).length > (specEncodeVarint v.serialType ++ serialsBytes vs).length) := by
          simp only [List.length_append]; omega
        simp only [hused_ok, ↓reduceIte, decodeValue_encode_payload v hfit_v (payloadBytes vs),
          List.drop_left]
        rw [ih hfit_vs (v :: acc)]
        simp
      · exact List.cons_ne_nil b bs

/-- Abstract record roundtrip on the human-owned `VSqlite.Specs.Record` specification. -/
theorem spec_record_roundtrip (values : List Value)
    (hfit : ∀ v ∈ values, fitsSerialType v = true)
    (hhs : headerSize (serialsBytes values).length < 2^64) :
    decode (encode values) = some values := by
  unfold decode encode
  change (match specDecodeVarint (specEncodeVarint (UInt64.ofNat (headerSize (serialsBytes values).length)) ++
      serialsBytes values ++ payloadBytes values) with
    | none => none
    | some (hs, used) =>
        if !canonicalVarint (specEncodeVarint (UInt64.ofNat (headerSize (serialsBytes values).length)) ++
            serialsBytes values ++ payloadBytes values) hs used ∨ hs.toNat < used ∨
            hs.toNat > (specEncodeVarint (UInt64.ofNat (headerSize (serialsBytes values).length)) ++
            serialsBytes values ++ payloadBytes values).length then none
        else
          match decodeValues (((specEncodeVarint (UInt64.ofNat (headerSize (serialsBytes values).length)) ++
            serialsBytes values ++ payloadBytes values).take hs.toNat).drop used)
            ((specEncodeVarint (UInt64.ofNat (headerSize (serialsBytes values).length)) ++
            serialsBytes values ++ payloadBytes values).drop hs.toNat) [] with
          | none => none
          | some (vs, rest) => if rest.isEmpty then some vs else none) = some values
  set hs := headerSize (serialsBytes values).length
  set hdrVar := specEncodeVarint (UInt64.ofNat hs)
  rw [List.append_assoc]
  rw [specDecodeVarint_encode_append (UInt64.ofNat hs) (serialsBytes values ++ payloadBytes values)]
  have hhs_nat : (UInt64.ofNat hs).toNat = hs := by
    change hs % 2^64 = hs; exact Nat.mod_eq_of_lt hhs
  have hvar_len : hdrVar.length = hs - (serialsBytes values).length :=
    specEncodeVarint_headerSize_len (serialsBytes values).length hhs
  have hhs_ge : (serialsBytes values).length ≤ hs := by
    dsimp [hs]; unfold headerSize; dsimp only; omega
  have hsum : hdrVar.length + (serialsBytes values).length = hs := by omega
  have hcanon : canonicalVarint (hdrVar ++ (serialsBytes values ++ payloadBytes values))
      (UInt64.ofNat hs) hdrVar.length = true := by
    simp [canonicalVarint, hdrVar]
  have htake : ((hdrVar ++ (serialsBytes values ++ payloadBytes values)).take hs).drop hdrVar.length =
      serialsBytes values := by
    rw [← List.append_assoc, ← hsum, ← List.length_append, List.take_left, List.drop_left]
  have hdrop : (hdrVar ++ (serialsBytes values ++ payloadBytes values)).drop hs =
      payloadBytes values := by
    rw [← List.append_assoc, ← hsum, ← List.length_append, List.drop_left]
  have hlt1 : ¬(hs < hdrVar.length) := by omega
  have hlt2 : ¬(hs > (hdrVar ++ (serialsBytes values ++ payloadBytes values)).length) := by
    simp only [List.length_append]; omega
  have hhdr_eq : (specEncodeVarint (UInt64.ofNat hs)).length = hdrVar.length := rfl
  simp only [hhdr_eq, hcanon, Bool.not_true, Bool.false_eq_true, hhs_nat, hlt1, hlt2, or_self,
    ↓reduceIte, htake, hdrop, decodeValues_encode_append values hfit [], List.isEmpty_nil,
    List.reverse_nil, List.nil_append]

/-- End-to-end Rust record roundtrip: for EVERY `values : Slice RecordValue`,
    whenever `encode_record values` succeeds with `Ok encoded`,
    `decode_record (Vec.deref encoded)` succeeds with `Ok decoded` and
    `decoded.val = values.val` (exact equality, including IEEE-754 float bits and raw text bytes). -/
theorem rust_record_roundtrip (values : Slice RecordValue) :
    encode_record values ⦃ r =>
      ∀ encoded, r = core.result.Result.Ok encoded →
        decode_record (alloc.vec.Vec.deref encoded) ⦃ r' =>
          ∃ decoded, r' = core.result.Result.Ok decoded ∧
            decoded.val = values.val ⦄ ⦄ := by
  exact Aeneas.Std.WP.spec_mono (encode_record_refines_spec values) (fun r hr encoded hok => by
    rcases hr encoded hok with ⟨hfit, hhs_le, henc_eq⟩
    have hhs_lt64 : headerSize (serialsBytes (toSpecValues values.val)).length < 2^64 := by
      have h2 : Std.Usize.max < 2^64 := by
        cases System.Platform.numBits_eq <;> simp [Std.Usize.max, Usize.numBits, *]
      omega
    have hderef : (alloc.vec.Vec.deref encoded).val = encoded.val := by simp [alloc.vec.Vec.deref]
    have hdec := decode_record_refines_spec (alloc.vec.Vec.deref encoded)
    exact Aeneas.Std.WP.spec_mono hdec (fun r' hr' => by
      rw [hderef, henc_eq, spec_record_roundtrip (toSpecValues values.val) hfit hhs_lt64] at hr'
      rcases hr' with ⟨decoded, rfl, hspec_eq⟩
      exact ⟨decoded, rfl, toSpecValues_injective hspec_eq⟩))

end VSqlite.Proofs.Record
