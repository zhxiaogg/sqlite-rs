/-
  Kernel-checked Lean 4 proofs for the SQLite3 WAL header, frame header,
  and cumulative checksum codec (`Proofs.WalCodec`).
-/
import Specs.WalCodec
import Std.Tactic.BVDecide

namespace VSqlite.Proofs.WalCodec

open VSqlite.Specs (Error)
open VSqlite.Specs.WalCodec

/-- Helper: round-trip for `writeBeU32` followed by `readBeU32`. -/
@[simp]
theorem readBeU32_writeBeU32 (x : UInt32) :
    readBeU32
      ((x >>> 24) &&& 0xff).toUInt8
      ((x >>> 16) &&& 0xff).toUInt8
      ((x >>> 8)  &&& 0xff).toUInt8
      (x &&& 0xff).toUInt8 = x := by
  unfold readBeU32
  bv_decide

/-- Variant of `readBeU32_writeBeU32` matching Lean's `simp` normal form for `toUInt8`. -/
@[simp]
theorem readBeU32_writeBeU32' (x : UInt32) :
    readBeU32
      ((x >>> 24).toUInt8 &&& 255)
      ((x >>> 16).toUInt8 &&& 255)
      ((x >>> 8).toUInt8 &&& 255)
      (x.toUInt8 &&& 255) = x := by
  unfold readBeU32
  bv_decide

/-- Round-trip for `WalChecksumEndian.toMagic` followed by `fromMagic`. -/
theorem endian_fromMagic_toMagic (e : WalChecksumEndian) :
    WalChecksumEndian.fromMagic e.toMagic = Except.ok e := by
  cases e <;> simp [WalChecksumEndian.fromMagic, WalChecksumEndian.toMagic, walMagicLE, walMagicBE]

/-- `walChecksum` is total on arbitrary byte lists. -/
theorem walChecksum_total (bytes : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian) :
    (∃ st, walChecksum bytes init endian = Except.ok st) ∨
    (∃ e, walChecksum bytes init endian = Except.error e) := by
  cases h : walChecksum bytes init endian with
  | ok st => exact Or.inl ⟨st, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

/-- `decodeWalHeader` is total and panic-free on arbitrary byte lists. -/
theorem decodeWalHeader_total (bytes : List UInt8) :
    (∃ h, decodeWalHeader bytes = Except.ok h) ∨
    (∃ e, decodeWalHeader bytes = Except.error e) := by
  cases h : decodeWalHeader bytes with
  | ok hdr => exact Or.inl ⟨hdr, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

/-- `decodeWalFrameHeader` is total and panic-free on arbitrary byte lists. -/
theorem decodeWalFrameHeader_total (bytes : List UInt8) :
    (∃ h, decodeWalFrameHeader bytes = Except.ok h) ∨
    (∃ e, decodeWalFrameHeader bytes = Except.error e) := by
  cases h : decodeWalFrameHeader bytes with
  | ok hdr => exact Or.inl ⟨hdr, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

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

/-- Explicit 8-byte-aligned composition corollary. -/
theorem walChecksum_append_aligned
    (a b : List UInt8) (init : UInt32 × UInt32) (endian : WalChecksumEndian)
    (halign : a.length % 8 = 0) :
    ∃ st, walChecksum a init endian = Except.ok st ∧
      walChecksum (a ++ b) init endian = walChecksum b st endian := by
  obtain ⟨st, hst⟩ := walChecksum_aligned_ok a init endian halign
  exact ⟨st, hst, walChecksum_append a b init st endian hst⟩

/-- Short-input rejection for `decodeWalFrameHeader`. -/
theorem decodeWalFrameHeader_short (bytes : List UInt8) (hlt : bytes.length < 24) :
    decodeWalFrameHeader bytes = Except.error Error.unexpectedEof := by
  unfold decodeWalFrameHeader
  split
  · simp_all [List.length_cons]
    omega
  · rfl

/-- Short-input rejection for `decodeWalHeader`. -/
theorem decodeWalHeader_short (bytes : List UInt8) (hlt : bytes.length < 32) :
    decodeWalHeader bytes = Except.error Error.unexpectedEof := by
  unfold decodeWalHeader
  split
  · simp_all [List.length_cons]
    omega
  · rfl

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
