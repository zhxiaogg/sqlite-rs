/-
  Kernel-checked Lean 4 proofs for the SQLite3 WAL header, frame header,
  and cumulative checksum codec (`Proofs.WalCodec`).
-/
import Specs.WalCodec

namespace VSqlite.Proofs.WalCodec

open VSqlite.Specs (Error)
open VSqlite.Specs.WalCodec

theorem byte_lt (n k : Nat) : n / 2 ^ k % 256 < 256 := by omega
theorem mod_div_decompose (n base : Nat) :
    n / base % 256 * base + n % base = n % (256 * base) := by
  have hdiv : n % (256 * base) / base = n / base % 256 := by
    rw [Nat.mul_comm]
    exact Nat.mod_mul_right_div_self n base 256
  calc
    n / base % 256 * base + n % base =
        (n % (256 * base)) % base + base * ((n % (256 * base)) / base) := by
      rw [hdiv]
      have hmod : (n % (256 * base)) % base = n % base :=
        Nat.mod_mod_of_dvd n (Nat.dvd_mul_left base 256)
      rw [hmod, Nat.mul_comm (n / base % 256) base, Nat.add_comm]
    _ = n % (256 * base) := Nat.mod_add_div _ _


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- Helper: round-trip for `writeBeU32` followed by `readBeU32`. -/
@[simp]
theorem readBeU32_writeBeU32 (x : UInt32) :
    readBeU32
      ((x >>> 24) &&& 0xff).toUInt8
      ((x >>> 16) &&& 0xff).toUInt8
      ((x >>> 8)  &&& 0xff).toUInt8
      (x &&& 0xff).toUInt8 = x := by
  apply UInt32.toNat_inj.1
  simp only [readBeU32, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt32.toNat_and, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
  simp only [Nat.and_two_pow_sub_one_eq_mod (n := 8), show 2 ^ 8 = 256 by decide]
  simp only [Nat.mod_mod]
  have hb3 := byte_lt x.toNat 0
  simp only [Nat.reducePow, Nat.div_one] at hb3 ⊢
  rw [Nat.mod_eq_of_lt (by omega : x.toNat / 16777216 % 256 * 16777216 < 4294967296),
    Nat.mod_eq_of_lt (by omega : x.toNat / 65536 % 256 * 65536 < 4294967296),
    Nat.mod_eq_of_lt (by omega : x.toNat / 256 % 256 * 256 < 4294967296)]
  have hrest0 : x.toNat / 256 % 256 * 256 + x.toNat % 256 = x.toNat % 65536 := by
    simpa using mod_div_decompose x.toNat 256
  have hrest1 : x.toNat / 65536 % 256 * 65536 + x.toNat % 65536 = x.toNat % 16777216 := by
    simpa using mod_div_decompose x.toNat 65536
  have hor0 := Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb3
    (x.toNat / 256 % 256)
  have hor1 := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by omega : x.toNat % 65536 < 2 ^ 16)
    (x.toNat / 65536 % 256)
  have hor2 := Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by omega : x.toNat % 16777216 < 2 ^ 24)
    (x.toNat / 16777216 % 256)
  simp only [Nat.shiftLeft_eq, hrest0, hrest1, show 2 ^ 8 = 256 by decide,
    show 2 ^ 16 = 65536 by decide, show 2 ^ 24 = 16777216 by decide] at hor0 hor1 hor2
  have hout : x.toNat / 16777216 % 256 * 16777216 |||
      (x.toNat / 65536 % 256 * 65536 |||
        (x.toNat / 256 % 256 * 256 ||| x.toNat % 256)) = x.toNat := by
    rw [← hor0, ← hor1, ← hor2]
    have hx := x.toBitVec.isLt
    rw [show x.toNat / 16777216 % 256 = x.toNat / 16777216 by
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simpa using hx))]
    exact by
      simpa [Nat.mul_comm] using Nat.div_add_mod x.toNat 16777216
  simpa only [Nat.or_assoc] using hout

/-- Variant of `readBeU32_writeBeU32` matching Lean's `simp` normal form for `toUInt8`. -/
@[simp]
theorem readBeU32_writeBeU32' (x : UInt32) :
    readBeU32
      ((x >>> 24).toUInt8 &&& 255)
      ((x >>> 16).toUInt8 &&& 255)
      ((x >>> 8).toUInt8 &&& 255)
      (x.toUInt8 &&& 255) = x := by
  change readBeU32
    ((x >>> 24).toUInt8 &&& (0xff : UInt32).toUInt8)
    ((x >>> 16).toUInt8 &&& (0xff : UInt32).toUInt8)
    ((x >>> 8).toUInt8 &&& (0xff : UInt32).toUInt8)
    (x.toUInt8 &&& (0xff : UInt32).toUInt8) = x
  simpa only [UInt32.toUInt8_and] using readBeU32_writeBeU32 x

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- Natural-number value of a big-endian four-byte word. -/
theorem readBeU32_toNat (b0 b1 b2 b3 : UInt8) :
    (readBeU32 b0 b1 b2 b3).toNat =
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat := by
  have hb0 := b0.toBitVec.isLt
  have hb1 := b1.toBitVec.isLt
  have hb2 := b2.toBitVec.isLt
  have hb3 := b3.toBitVec.isLt
  change b0.toNat < 256 at hb0
  change b1.toNat < 256 at hb1
  change b2.toNat < 256 at hb2
  change b3.toNat < 256 at hb3
  simp only [readBeU32, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b0.toNat * 16777216 < 4294967296),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 65536 < 4294967296),
    Nat.mod_eq_of_lt (by omega : b2.toNat * 256 < 4294967296)]
  have hor0 := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by omega : b3.toNat < 2 ^ 8)
    b2.toNat
  have hor1 := Nat.shiftLeft_add_eq_or_of_lt (i := 16)
    (by omega : b2.toNat * 256 + b3.toNat < 2 ^ 16) b1.toNat
  have hor2 := Nat.shiftLeft_add_eq_or_of_lt (i := 24)
    (by omega : b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat) < 2 ^ 24) b0.toNat
  have h0 : b2.toNat * 256 ||| b3.toNat = b2.toNat * 256 + b3.toNat := by
    simpa [Nat.shiftLeft_eq] using hor0.symm
  have h1 : b1.toNat * 65536 ||| (b2.toNat * 256 + b3.toNat) =
      b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat) := by
    simpa [Nat.shiftLeft_eq] using hor1.symm
  have h2 : b0.toNat * 16777216 ||| (b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat)) =
      b0.toNat * 16777216 + (b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat)) := by
    simpa [Nat.shiftLeft_eq] using hor2.symm
  rw [Nat.or_assoc, Nat.or_assoc, h0, h1, h2]
  omega


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- Decoding four bytes and encoding them again is the identity. -/
theorem writeBeU32_readBeU32 (b0 b1 b2 b3 : UInt8) :
    writeBeU32 (readBeU32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hb0 := b0.toBitVec.isLt
  have hb1 := b1.toBitVec.isLt
  have hb2 := b2.toBitVec.isLt
  have hb3 := b3.toBitVec.isLt
  change b0.toNat < 256 at hb0
  change b1.toNat < 256 at hb1
  change b2.toNat < 256 at hb2
  change b3.toNat < 256 at hb3
  have hbyte0 : (((readBeU32 b0 b1 b2 b3 >>> 24) &&& 0xff).toUInt8) = b0 := by
    apply UInt8.toNat_inj.1
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.shiftRight_eq_div_pow,
      readBeU32_toNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod (n := 8), show 2 ^ 8 = 256 by decide,
      Nat.mod_mod]
    omega
  have hbyte1 : (((readBeU32 b0 b1 b2 b3 >>> 16) &&& 0xff).toUInt8) = b1 := by
    apply UInt8.toNat_inj.1
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.shiftRight_eq_div_pow,
      readBeU32_toNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod (n := 8), show 2 ^ 8 = 256 by decide,
      Nat.mod_mod]
    omega
  have hbyte2 : (((readBeU32 b0 b1 b2 b3 >>> 8) &&& 0xff).toUInt8) = b2 := by
    apply UInt8.toNat_inj.1
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.shiftRight_eq_div_pow,
      readBeU32_toNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod (n := 8), show 2 ^ 8 = 256 by decide,
      Nat.mod_mod]
    omega
  have hbyte3 : (((readBeU32 b0 b1 b2 b3) &&& 0xff).toUInt8) = b3 := by
    apply UInt8.toNat_inj.1
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, readBeU32_toNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
    simp only [Nat.and_two_pow_sub_one_eq_mod (n := 8), show 2 ^ 8 = 256 by decide,
      Nat.mod_mod]
    omega
  simp [writeBeU32, hbyte0, hbyte1, hbyte2, hbyte3]

/-- Round-trip for `WalChecksumEndian.toMagic` followed by `fromMagic`. -/
theorem endian_fromMagic_toMagic (e : WalChecksumEndian) :
    WalChecksumEndian.fromMagic e.toMagic = Except.ok e := by
  cases e <;> simp [WalChecksumEndian.fromMagic, WalChecksumEndian.toMagic, walMagicLE, walMagicBE]

/-- A successfully parsed magic number is exactly the endianness magic. -/
theorem endian_fromMagic_ok (m : UInt32) (e : WalChecksumEndian)
    (h : WalChecksumEndian.fromMagic m = Except.ok e) : e.toMagic = m := by
  unfold WalChecksumEndian.fromMagic at h
  by_cases hle : m = walMagicLE
  · simp only [hle, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst e
    exact hle.symm
  · have hle' : (m == walMagicLE) = false := by simpa using hle
    simp only [hle', Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbe : m = walMagicBE
    · simp only [hbe, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst e
      exact hbe.symm
    · have hbe' : (m == walMagicBE) = false := by simpa using hbe
      simp [hbe'] at h

/-- `walChecksum` rejects any input whose length is not a multiple of 8. -/
theorem walChecksum_unaligned_err :
    ∀ (bytes : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian),
      bytes.length % 8 ≠ 0 → walChecksum bytes init endian = Except.error Error.corrupt
  | [], _, _, h => by simp at h
  | [_], _, _, _ => rfl
  | [_, _], _, _, _ => rfl
  | [_, _, _], _, _, _ => rfl
  | [_, _, _, _], _, _, _ => rfl
  | [_, _, _, _, _], _, _, _ => rfl
  | [_, _, _, _, _, _], _, _, _ => rfl
  | [_, _, _, _, _, _, _], _, _, _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, init, endian, h => by
    simp only [walChecksum]
    have hrest : rest.length % 8 ≠ 0 := by
      simp only [List.length_cons] at h
      omega
    exact walChecksum_unaligned_err rest _ endian hrest

/-- Cumulative checksum composition: hashing `a ++ b` equals hashing `b` starting from
    the state produced by hashing `a`. -/
theorem walChecksum_append :
    ∀ (a b : List UInt8) (init st : UInt32 × UInt32) (endian : WalChecksumEndian),
      walChecksum a init endian = Except.ok st →
      walChecksum (a ++ b) init endian = walChecksum b st endian
  | [], b, init, st, endian, ha => by
    simp only [walChecksum, Except.ok.injEq] at ha
    subst ha
    simp
  | [_], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _, _, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _, _, _, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _, _, _, _, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | [_, _, _, _, _, _, _], _, _, _, _, ha => by simp [walChecksum] at ha
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, b, init, st, endian, ha => by
    simp only [List.cons_append, walChecksum] at ha ⊢
    exact walChecksum_append rest b _ st endian ha

/-- For any 8-byte-aligned chunk `a`, `walChecksum a init endian` succeeds and
    composes cleanly with any suffix `b`. -/
theorem walChecksum_aligned_ok :
    ∀ (a : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian),
      a.length % 8 = 0 →
      ∃ st, walChecksum a init endian = Except.ok st
  | [], init, _, _ => ⟨init, rfl⟩
  | [_], _, _, h => by simp at h
  | [_, _], _, _, h => by simp at h
  | [_, _, _], _, _, h => by simp at h
  | [_, _, _, _], _, _, h => by simp at h
  | [_, _, _, _, _], _, _, h => by simp at h
  | [_, _, _, _, _, _], _, _, h => by simp at h
  | [_, _, _, _, _, _, _], _, _, h => by simp at h
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, init, endian, h => by
    have hrest : rest.length % 8 = 0 := by
      simp only [List.length_cons] at h
      omega
    simpa only [walChecksum] using walChecksum_aligned_ok rest _ endian hrest

/-- Exact success condition: `walChecksum` succeeds precisely for 8-byte-aligned input. -/
theorem walChecksum_ok_iff_aligned :
    ∀ (bytes : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian),
      (∃ st, walChecksum bytes init endian = Except.ok st) ↔ bytes.length % 8 = 0
  | [], init, endian => by simp [walChecksum]
  | [_], _, _ => by simp [walChecksum]
  | [_, _], _, _ => by simp [walChecksum]
  | [_, _, _], _, _ => by simp [walChecksum]
  | [_, _, _, _], _, _ => by simp [walChecksum]
  | [_, _, _, _, _], _, _ => by simp [walChecksum]
  | [_, _, _, _, _, _], _, _ => by simp [walChecksum]
  | [_, _, _, _, _, _, _], _, _ => by simp [walChecksum]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, init, endian => by
    simp only [List.length_cons, walChecksum]
    rw [walChecksum_ok_iff_aligned]
    omega

/-- Exact error condition: `walChecksum` fails precisely for unaligned input, always
    with `Error.corrupt`. -/
theorem walChecksum_err_iff_unaligned (bytes : List UInt8) (init : UInt32 × UInt32)
    (endian : WalChecksumEndian) :
    (∃ e, walChecksum bytes init endian = Except.error e) ↔ bytes.length % 8 ≠ 0 := by
  constructor
  · intro herr halign
    obtain ⟨st, hok⟩ := walChecksum_aligned_ok bytes init endian halign
    obtain ⟨e, he⟩ := herr
    rw [hok] at he
    contradiction
  · intro hunaligned
    exact ⟨Error.corrupt, walChecksum_unaligned_err bytes init endian hunaligned⟩

/-- Explicit 8-byte-aligned composition corollary. -/
theorem walChecksum_append_aligned
    (a b : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian)
    (halign : a.length % 8 = 0) :
    ∃ st, walChecksum a init endian = Except.ok st ∧
      walChecksum (a ++ b) init endian = walChecksum b st endian := by
  obtain ⟨st, hst⟩ := walChecksum_aligned_ok a init endian halign
  exact ⟨st, hst, walChecksum_append a b init st endian hst⟩

/-- Exact successful frame decoding: the input consists of 24 field bytes and
    arbitrary trailing bytes, and every decoded field is read from those bytes. -/
theorem decodeWalFrameHeader_ok_iff (bytes : List UInt8) (h : WalFrameHeader) :
    decodeWalFrameHeader bytes = Except.ok h ↔
      ∃ p0 p1 p2 p3 d0 d1 d2 d3 s10 s11 s12 s13 s20 s21 s22 s23
        k10 k11 k12 k13 k20 k21 k22 k23 rest,
        bytes = [p0, p1, p2, p3, d0, d1, d2, d3, s10, s11, s12, s13,
          s20, s21, s22, s23, k10, k11, k12, k13, k20, k21, k22, k23] ++ rest ∧
        h = {
          pageNumber := readBeU32 p0 p1 p2 p3,
          dbSizeAfterCommit := readBeU32 d0 d1 d2 d3,
          salt1 := readBeU32 s10 s11 s12 s13,
          salt2 := readBeU32 s20 s21 s22 s23,
          checksum1 := readBeU32 k10 k11 k12 k13,
          checksum2 := readBeU32 k20 k21 k22 k23 } := by
  unfold decodeWalFrameHeader
  constructor
  · intro hdecode
    split at hdecode
    · next p0 p1 p2 p3 d0 d1 d2 d3 s10 s11 s12 s13 s20 s21 s22 s23
        k10 k11 k12 k13 k20 k21 k22 k23 rest =>
      simp only [Except.ok.injEq] at hdecode
      exact ⟨p0, p1, p2, p3, d0, d1, d2, d3, s10, s11, s12, s13,
        s20, s21, s22, s23, k10, k11, k12, k13, k20, k21, k22, k23, rest,
        rfl, hdecode.symm⟩
    · contradiction
  · rintro ⟨p0, p1, p2, p3, d0, d1, d2, d3, s10, s11, s12, s13,
      s20, s21, s22, s23, k10, k11, k12, k13, k20, k21, k22, k23, rest,
      rfl, rfl⟩
    rfl

/-- Every frame-header decoding error is exactly `unexpectedEof`. -/
theorem decodeWalFrameHeader_err_eq (bytes : List UInt8) (e : Error)
    (he : decodeWalFrameHeader bytes = Except.error e) : e = Error.unexpectedEof := by
  unfold decodeWalFrameHeader at he
  split at he <;> simp_all

theorem frame_prefix (bytes : List UInt8) (h : 24 ≤ bytes.length) :
    ∃ p0 p1 p2 p3 d0 d1 d2 d3 s10 s11 s12 s13 s20 s21 s22 s23
      k10 k11 k12 k13 k20 k21 k22 k23 rest,
      bytes = [p0,p1,p2,p3,d0,d1,d2,d3,s10,s11,s12,s13,s20,s21,s22,s23,
        k10,k11,k12,k13,k20,k21,k22,k23] ++ rest := by
  match bytes with
  | p0 :: p1 :: p2 :: p3 ::
    d0 :: d1 :: d2 :: d3 ::
    s10 :: s11 :: s12 :: s13 ::
    s20 :: s21 :: s22 :: s23 ::
    k10 :: k11 :: k12 :: k13 ::
    k20 :: k21 :: k22 :: k23 :: rest =>
    exact ⟨p0,p1,p2,p3,d0,d1,d2,d3,s10,s11,s12,s13,s20,s21,s22,s23,
      k10,k11,k12,k13,k20,k21,k22,k23,rest,rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
    [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] |
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp at h

/-- Exact error condition: only an input shorter than 24 bytes fails. -/
theorem decodeWalFrameHeader_err_iff_short (bytes : List UInt8) :
    (∃ e, decodeWalFrameHeader bytes = Except.error e) ↔ bytes.length < 24 := by
  constructor
  · rintro ⟨e, he⟩
    apply Classical.byContradiction
    intro hn
    have hge : 24 ≤ bytes.length := by omega
    obtain ⟨p0,p1,p2,p3,d0,d1,d2,d3,s10,s11,s12,s13,s20,s21,s22,s23,
      k10,k11,k12,k13,k20,k21,k22,k23,rest,hbytes⟩ := frame_prefix bytes hge
    subst bytes
    simp [decodeWalFrameHeader] at he
  · intro hlt
    exact ⟨Error.unexpectedEof, by
      unfold decodeWalFrameHeader
      split
      · simp_all [List.length_cons]
        omega
      · rfl⟩


/-- Every frame-header encoding is exactly 24 bytes. -/
theorem encodeWalFrameHeader_length (h : WalFrameHeader) :
    (encodeWalFrameHeader h).length = walFrameHeaderSize := by
  simp [encodeWalFrameHeader, writeBeU32, walFrameHeaderSize]

/-- A word encoding is exactly four bytes. -/
theorem writeBeU32_length (x : UInt32) : (writeBeU32 x).length = 4 := by
  simp [writeBeU32]

/-- Short-input rejection for `decodeWalHeader`. -/
theorem decodeWalHeader_short (bytes : List UInt8) (hlt : bytes.length < 32) :
    decodeWalHeader bytes = Except.error Error.unexpectedEof := by
  unfold decodeWalHeader
  split
  · simp_all [List.length_cons]
    omega
  · rfl

/-- The checksummed WAL prefix is exactly 24 bytes. -/
theorem walHeader_encodePrefix_length (h : WalHeader) : h.encodePrefix.length = walHeaderChecksumPrefixSize := by
  simp [WalHeader.encodePrefix, writeBeU32, walHeaderChecksumPrefixSize]

/-- Every successfully encoded WAL header is exactly 32 bytes. -/
theorem encodeWalHeader_ok_length (h : WalHeader) (bs : List UInt8) (he : encodeWalHeader h = Except.ok bs) :
    bs.length = walHeaderSize := by
  unfold encodeWalHeader at he
  split at he
  · contradiction
  · split at he
    · contradiction
    · split at he
      · contradiction
      · next c1 c2 hck =>
        split at he
        · contradiction
        · simp only [Except.ok.injEq] at he
          subst bs
          simp [WalHeader.encodePrefix, writeBeU32, walHeaderSize]

/-- Successful WAL decoding reconstructs exactly the first 32 input bytes. -/
theorem decodeWalHeader_ok_prefix (bytes : List UInt8) (h : WalHeader) (hh : decodeWalHeader bytes = Except.ok h) :
    bytes.take walHeaderSize = h.encodePrefix ++ writeBeU32 h.checksum1 ++ writeBeU32 h.checksum2 := by
  unfold decodeWalHeader at hh
  split at hh
  · next m0 m1 m2 m3 v0 v1 v2 v3 p0 p1 p2 p3 c0 c1 c2 c3
      s10 s11 s12 s13 s20 s21 s22 s23 k10 k11 k12 k13 k20 k21 k22 k23 rest =>
    dsimp only at hh
    cases hmagic : WalChecksumEndian.fromMagic (readBeU32 m0 m1 m2 m3) with
    | error e => rw [hmagic] at hh; contradiction
    | ok endian =>
      rw [hmagic] at hh
      dsimp only at hh
      split at hh
      · contradiction
      · split at hh
        · contradiction
        · split at hh
          · contradiction
          · next ec1 ec2 hck =>
            split at hh
            · contradiction
            · injection hh with hheader
              subst h
              simp only [walHeaderSize, List.take_zero, List.take_succ_cons,
                WalHeader.encodePrefix, writeBeU32_readBeU32,
                endian_fromMagic_ok _ _ hmagic, List.cons_append, List.nil_append]
  · contradiction

/-- Any successfully decoded WAL header satisfies all format, page-size, and
    checksum invariants. -/
theorem decodeWalHeader_ok_valid (bytes : List UInt8) (h : WalHeader)
    (hh : decodeWalHeader bytes = Except.ok h) : h.isValid = true := by
  unfold decodeWalHeader at hh
  split at hh
  · next m0 m1 m2 m3 v0 v1 v2 v3 p0 p1 p2 p3 c0 c1 c2 c3
      s10 s11 s12 s13 s20 s21 s22 s23 k10 k11 k12 k13 k20 k21 k22 k23 rest =>
    dsimp only at hh
    cases hmagic : WalChecksumEndian.fromMagic (readBeU32 m0 m1 m2 m3) with
    | error e => rw [hmagic] at hh; contradiction
    | ok endian =>
      rw [hmagic] at hh
      dsimp only at hh
      split at hh
      · next hfv => simp [bne_iff_ne] at hfv; contradiction
      · next hfv =>
        have hfv' : readBeU32 v0 v1 v2 v3 = walFormatVersion := by
          apply bne_eq_false_iff_eq.mp
          exact Bool.of_not_eq_true hfv
        split at hh
        · next hps => contradiction
        · next hps =>
          have hps' : isValidPageSize (readBeU32 p0 p1 p2 p3) = true := by
            simpa using hps
          cases hck : walChecksum [m0, m1, m2, m3, v0, v1, v2, v3, p0, p1, p2, p3,
              c0, c1, c2, c3, s10, s11, s12, s13, s20, s21, s22, s23] (0, 0) endian with
          | error e => rw [hck] at hh; contradiction
          | ok p =>
            obtain ⟨ec1, ec2⟩ := p
            rw [hck] at hh
            dsimp only at hh
            split at hh
            · next hbad => simp [Bool.or_eq_true, bne_iff_ne] at hbad; contradiction
            · next hgood =>
              have hgood' : readBeU32 k10 k11 k12 k13 = ec1 ∧
                  readBeU32 k20 k21 k22 k23 = ec2 := by
                have h := Bool.or_eq_false_iff.mp (Bool.of_not_eq_true hgood)
                exact ⟨bne_eq_false_iff_eq.mp h.1, bne_eq_false_iff_eq.mp h.2⟩
              injection hh with hheader
              subst h
              have hprefix : WalHeader.encodePrefix {
                  endian := endian,
                  formatVersion := readBeU32 v0 v1 v2 v3,
                  pageSize := readBeU32 p0 p1 p2 p3,
                  checkpointSeq := readBeU32 c0 c1 c2 c3,
                  salt1 := readBeU32 s10 s11 s12 s13,
                  salt2 := readBeU32 s20 s21 s22 s23,
                  checksum1 := readBeU32 k10 k11 k12 k13,
                  checksum2 := readBeU32 k20 k21 k22 k23 } =
                  [m0, m1, m2, m3, v0, v1, v2, v3, p0, p1, p2, p3,
                    c0, c1, c2, c3, s10, s11, s12, s13, s20, s21, s22, s23] := by
                simp only [WalHeader.encodePrefix, List.append_assoc,
                  writeBeU32_readBeU32, List.cons_append, List.nil_append]
                rw [endian_fromMagic_ok _ _ hmagic, writeBeU32_readBeU32]
                rfl
              simp only [hfv', hgood'.1, hgood'.2] at hprefix
              simp only [WalHeader.isValid, hfv', beq_self_eq_true, hps',
                WalHeader.computeChecksum, hprefix, hck, hgood'.1, hgood'.2,
                beq_self_eq_true, Bool.and_self]
  · contradiction

/-- Encode/decode round-trip correctness for any `WalFrameHeader`. -/
theorem walFrameHeader_roundtrip (h : WalFrameHeader) :
    decodeWalFrameHeader (encodeWalFrameHeader h) = Except.ok h := by
  cases h with
  | mk p d s1 s2 k1 k2 =>
    simp [encodeWalFrameHeader, decodeWalFrameHeader, writeBeU32]

/-- Encode/decode round-trip correctness for any valid `WalHeader`. -/
theorem walHeader_roundtrip (h : WalHeader) (hvalid : h.isValid = true) :
    ∃ bs, encodeWalHeader h = Except.ok bs ∧ decodeWalHeader bs = Except.ok h := by
  unfold WalHeader.isValid at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  obtain ⟨⟨hfv, hps⟩, hck⟩ := hvalid
  cases hcomp : h.computeChecksum with
  | error e =>
    simp [hcomp] at hck
  | ok p =>
    cases p with
    | mk c1 c2 =>
      simp [hcomp, Bool.and_eq_true, beq_iff_eq] at hck
      obtain ⟨hc1, hc2⟩ := hck
      refine ⟨h.encodePrefix ++ writeBeU32 h.checksum1 ++ writeBeU32 h.checksum2, ?_, ?_⟩
      · simp [encodeWalHeader, hfv, hps, hcomp, hc1, hc2]
      · cases h with
        | mk endian fv ps cseq s1 s2 k1 k2 =>
          simp only [WalHeader.computeChecksum] at hcomp
          simp only at hfv hps hc1 hc2 hcomp
          subst hfv hc1 hc2
          simp [WalHeader.encodePrefix, writeBeU32] at hcomp
          simp [WalHeader.encodePrefix, writeBeU32, decodeWalHeader,
                endian_fromMagic_toMagic, hps, hcomp]

end VSqlite.Proofs.WalCodec
