/-
  Formal proofs for SQLite3 record encoding (`vsqlite_core.record.encode_record`).
  Verifies the Aeneas-translated Rust encoder against `VSqlite.Specs.Record.encode`.
-/
import Proofs.Record.Decode

open Aeneas Aeneas.Std Result
open vsqlite_core vsqlite_core.record
open VSqlite.Specs VSqlite.Specs.Record
open VSqlite.Proofs.Varint (u8ToUInt8 u64ToUInt64)

namespace VSqlite.Proofs.Record

/-! ### Section 5: Record encoding & exact refinement against `Specs.Record.encode` -/

/-- A record value's byte length fits inside SQLite's `u64` serial-type encoding (`12 + 2n` / `13 + 2n`). -/
def fitsSerialType : Value → Bool
  | .blob bs | .text bs => decide (bs.length ≤ (2^64 - 1 - 13) / 2)
  | _ => true

/-- Encoded serial-type varints of a list of values. -/
def serialsBytes (vs : List Value) : List UInt8 :=
  vs.flatMap (fun v => specEncodeVarint v.serialType)

/-- Concatenated payload bytes of a list of values. -/
def payloadBytes (vs : List Value) : List UInt8 :=
  vs.flatMap Value.payload

theorem integerSerialType_cases (bits : UInt64) :
    integerSerialType bits = 8 ∨ integerSerialType bits = 9 ∨
    integerSerialType bits = 1 ∨ integerSerialType bits = 2 ∨ integerSerialType bits = 3 ∨
    integerSerialType bits = 4 ∨ integerSerialType bits = 5 ∨ integerSerialType bits = 6 := by
  unfold integerSerialType; dsimp only
  repeat (split <;> try (simp; done))

theorem serialContentSize_value_serialType (v : Value) (hfit : fitsSerialType v) :
    serialContentSize v.serialType.toNat = some v.payload.length := by
  cases v with
  | null => rfl
  | real bits => simp [Value.serialType, Value.payload, serialContentSize, u64ToBE]
  | integer bits =>
    have hst := integerSerialType_cases bits
    simp only [Value.serialType, Value.payload]
    rcases hst with h | h | h | h | h | h | h | h <;>
      simp [h, serialContentSize, u64ToBE]
  | blob bs =>
    simp only [fitsSerialType, decide_eq_true_eq] at hfit
    simp only [Value.serialType, Value.payload]
    have hnat : (12 + 2 * UInt64.ofNat bs.length).toNat = 12 + 2 * bs.length := by
      change (12 + (2 * (bs.length % 2^64)) % 2^64) % 2^64 = 12 + 2 * bs.length
      omega
    rw [hnat]
    unfold serialContentSize
    have heven : (12 + 2 * bs.length) % 2 = 0 := by omega
    simp [show ¬(12 + 2 * bs.length = 8) by omega,
      show ¬(12 + 2 * bs.length = 9) by omega, show ¬(12 + 2 * bs.length = 1) by omega,
      show ¬(12 + 2 * bs.length = 2) by omega, show ¬(12 + 2 * bs.length = 3) by omega,
      show ¬(12 + 2 * bs.length = 4) by omega, show ¬(12 + 2 * bs.length = 5) by omega,
      show ¬(12 + 2 * bs.length = 6) by omega, show ¬(12 + 2 * bs.length = 7) by omega,
      show ¬(12 + 2 * bs.length = 10) by omega, show ¬(12 + 2 * bs.length = 11) by omega,
      heven]
  | text bs =>
    simp only [fitsSerialType, decide_eq_true_eq] at hfit
    simp only [Value.serialType, Value.payload]
    have hnat : (13 + 2 * UInt64.ofNat bs.length).toNat = 13 + 2 * bs.length := by
      change (13 + (2 * (bs.length % 2^64)) % 2^64) % 2^64 = 13 + 2 * bs.length
      omega
    rw [hnat]
    unfold serialContentSize
    simp [show ¬(13 + 2 * bs.length = 8) by omega,
      show ¬(13 + 2 * bs.length = 9) by omega, show ¬(13 + 2 * bs.length = 1) by omega,
      show ¬(13 + 2 * bs.length = 2) by omega, show ¬(13 + 2 * bs.length = 3) by omega,
      show ¬(13 + 2 * bs.length = 4) by omega, show ¬(13 + 2 * bs.length = 5) by omega,
      show ¬(13 + 2 * bs.length = 6) by omega, show ¬(13 + 2 * bs.length = 7) by omega,
      show ¬(13 + 2 * bs.length = 10) by omega, show ¬(13 + 2 * bs.length = 11) by omega]

private theorem u64_rmax_eq : U64.rMax = 2^64 - 1 := by decide
private theorem u64_max_eq : U64.max = 2^64 - 1 := by simp [U64.max, U64.numBits]

/-- Exact specification for `value_serial_type`. -/
theorem value_serial_type_spec (v : RecordValue) :
    value_serial_type v ⦃ r =>
      if fitsSerialType (toSpecValue v) then
        ∃ st, r = core.result.Result.Ok st ∧ u64ToUInt64 st = (toSpecValue v).serialType
      else
        r = core.result.Result.Err Error.Corrupt ⦄ := by
  unfold value_serial_type
  cases v with
  | Null =>
    simp only [WP.spec_ok, toSpecValue, fitsSerialType, ↓reduceIte, Value.serialType]
    exact ⟨0#u64, rfl, rfl⟩
  | Integer x =>
    have hi := integer_serial_type_spec x
    step with hi as ⟨ i, i_post ⟩
    simp only [toSpecValue, fitsSerialType, ↓reduceIte, Value.serialType]
    refine ⟨i, rfl, ?_⟩
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change i.val = (UInt64.ofNat (integerSerialType (i64ToUInt64 x))).toNat
    rw [i_post]
    have hlt : integerSerialType (i64ToUInt64 x) < 2^64 := by
      have := integerSerialType_cases (i64ToUInt64 x); omega
    change integerSerialType (i64ToUInt64 x) = integerSerialType (i64ToUInt64 x) % 2^64
    exact (Nat.mod_eq_of_lt hlt).symm
  | Real bits =>
    simp only [WP.spec_ok, toSpecValue, fitsSerialType, ↓reduceIte, Value.serialType]
    exact ⟨7#u64, rfl, rfl⟩
  | Blob bytes =>
    have hrmax : U64.rMax = 2^64 - 1 := u64_rmax_eq
    have h13 : 13 ≤ U64.rMax := by omega
    step*
    · have hlen : len.val = bytes.length := by rw [len_post, usize_cast_u64_val]; rfl
      have hgt : len.val > i2.val := by scalar_tac
      have hnot : fitsSerialType (toSpecValue (RecordValue.Blob bytes)) = false := by
        simp only [toSpecValue, fitsSerialType, decide_eq_false_iff_not, u8List, List.length_map]
        have : bytes.val.length = bytes.length := rfl
        omega
      simp [hnot]
    · have hlen : len.val = bytes.length := by rw [len_post, usize_cast_u64_val]; rfl
      have hle : len.val ≤ i2.val := by scalar_tac
      have hfit : fitsSerialType (toSpecValue (RecordValue.Blob bytes)) = true := by
        simp only [toSpecValue, fitsSerialType, decide_eq_true_eq, u8List, List.length_map]
        have : bytes.val.length = bytes.length := rfl
        omega
      simp only [hfit, ↓reduceIte]
      refine ⟨i4, rfl, ?_⟩
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change i4.val = (12 + 2 * UInt64.ofNat (u8List bytes.val).length).toNat
      have hblen : (u8List bytes.val).length = bytes.length := by simp [u8List]
      rw [hblen]
      change i4.val = (12 + (2 * (bytes.length % 2^64)) % 2^64) % 2^64
      omega
  | Text bytes =>
    have hrmax : U64.rMax = 2^64 - 1 := u64_rmax_eq
    have h13 : 13 ≤ U64.rMax := by omega
    step*
    · have hlen : len.val = bytes.length := by rw [len_post, usize_cast_u64_val]; rfl
      have hgt : len.val > i2.val := by scalar_tac
      have hnot : fitsSerialType (toSpecValue (RecordValue.Text bytes)) = false := by
        simp only [toSpecValue, fitsSerialType, decide_eq_false_iff_not, u8List, List.length_map]
        have : bytes.val.length = bytes.length := rfl
        omega
      simp [hnot]
    · have hlen : len.val = bytes.length := by rw [len_post, usize_cast_u64_val]; rfl
      have hle : len.val ≤ i2.val := by scalar_tac
      have hfit : fitsSerialType (toSpecValue (RecordValue.Text bytes)) = true := by
        simp only [toSpecValue, fitsSerialType, decide_eq_true_eq, u8List, List.length_map]
        have : bytes.val.length = bytes.length := rfl
        omega
      simp only [hfit, ↓reduceIte]
      refine ⟨i4, rfl, ?_⟩
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change i4.val = (13 + 2 * UInt64.ofNat (u8List bytes.val).length).toNat
      have hblen : (u8List bytes.val).length = bytes.length := by simp [u8List]
      rw [hblen]
      change i4.val = (13 + (2 * (bytes.length % 2^64)) % 2^64) % 2^64
      omega

private theorem list_cons_of_nonempty {α : Type} (l : List α) (hne : l.length ≠ 0) :
    l = l[0]'(by omega) :: l.drop 1 := by
  cases l with
  | nil => simp at hne
  | cons x xs => rfl

/-- Exact specification for `serial_types_len`: terminates and computes exact header & payload sizes. -/
theorem serial_types_len_spec :
    ∀ (n : Nat) (values : Slice RecordValue), values.length = n →
      serial_types_len values ⦃ r =>
        ∀ h p, r = core.result.Result.Ok (h, p) →
          (∀ v ∈ toSpecValues values.val, fitsSerialType v = true) ∧
          h.val = (serialsBytes (toSpecValues values.val)).length ∧
          p.val = (payloadBytes (toSpecValues values.val)).length ⦄ := by
  intro n
  induction n with
  | zero =>
    intro values hlen
    rw [serial_types_len.eq_def]
    step -- b ← Slice.is_empty values
    have hb : b = true := by cases b <;> simp_all
    simp only [hb, ↓reduceIte, WP.spec_ok]
    intro h p hok
    cases hok
    have hnil : values.val = [] := List.eq_nil_of_length_eq_zero hlen
    simp [hnil, toSpecValues, serialsBytes, payloadBytes]
  | succ k ih =>
    intro values hlen
    rw [serial_types_len.eq_def]
    step -- b ← Slice.is_empty values
    have hb : b = false := by cases b <;> simp_all
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    step -- rv ← Slice.index_usize values 0#usize
    have hv := value_serial_type_spec rv
    step with hv
    by_cases hfit0 : fitsSerialType (toSpecValue rv) = true
    · simp only [hfit0, ↓reduceIte] at r_post
      rcases r_post with ⟨val, rfl, hst_eq⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step -- s ← Slice.index values { start := 1 }
      have hslen : s.length = k := by scalar_tac
      have hrec := ih s hslen
      step with hrec
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok]
        step*
      | Ok p1 =>
        rcases p1 with ⟨header_len, payload_len⟩
        rcases r1_post header_len payload_len rfl with ⟨hfit_rest, hhl, hpl⟩
        simp only [bind_ok]
        have he := VSqlite.Proofs.Varint.encode_varint_refines_spec val (Array.repeat 9#usize 0#u8)
        step with he as ⟨ st_len, st_out, hst_len, _ ⟩
        have hcs := serial_type_content_size_spec val
        step with hcs
        have hsc_val : serialContentSize val.val = some (toSpecValue rv).payload.length := by
          have : val.val = (toSpecValue rv).serialType.toNat := by rw [← hst_eq]; rfl
          rw [this]
          exact serialContentSize_value_serialType (toSpecValue rv) hfit0
        rw [hsc_val] at r2_post
        by_cases hple : (toSpecValue rv).payload.length ≤ Std.Usize.max
        · simp only [hple, ↓reduceIte] at r2_post
          rcases r2_post with ⟨val2, rfl, hval2⟩
          simp only [bind_ok]
          step -- o ← Usize.checked_add header_len st_len
          step -- o1 ← Usize.checked_add payload_len val2
          cases o with
          | none => simp only [WP.spec_ok]; intro _ _ hok; cases hok
          | some h =>
            cases o1 with
            | none => simp only [WP.spec_ok]; intro _ _ hok; cases hok
            | some p =>
              simp only [WP.spec_ok]
              intro h' p' hok; cases hok
              have hcons : values.val = rv :: s.val := by
                have := list_cons_of_nonempty values.val (by change values.length ≠ 0; omega)
                rw [rv_post, s_post]; simpa [List.slice] using this
              have hh_eq : h.val = header_len.val + st_len.val := o_post.2.1
              have hp_eq : p.val = payload_len.val + val2.val := o1_post.2.1
              refine ⟨?_, ?_, ?_⟩
              · intro v hv_mem
                rw [hcons, toSpecValues, List.map_cons, List.mem_cons] at hv_mem
                rcases hv_mem with rfl | hv_mem
                · exact hfit0
                · exact hfit_rest v hv_mem
              · rw [hcons, toSpecValues, List.map_cons, serialsBytes, List.flatMap_cons,
                  List.length_append, ← serialsBytes, ← toSpecValues, ← hhl, hh_eq, hst_len, hst_eq]
                omega
              · rw [hcons, toSpecValues, List.map_cons, payloadBytes, List.flatMap_cons,
                  List.length_append, ← payloadBytes, ← toSpecValues, ← hpl, hp_eq, hval2]
                omega
        · simp only [hple, ↓reduceIte] at r2_post
          rw [r2_post]
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok]
          step*
    · simp only [hfit0] at r_post
      rw [r_post]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok]
      step*

private theorem extend_from_slice_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (hcap : v.length + s.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' =>
      v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hcap, ↓reduceDIte]
  have hclone : ∀ l : List Std.U8, List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold List.clone at ih ⊢
      simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone] at ih ⊢
      rw [ih]
      simp [Bind.bind, Pure.pure]
  rw [hclone s.val]
  simp [WP.spec_ok]

/-- Exact specification for `push_varint`. -/
theorem push_varint_spec (out : alloc.vec.Vec Std.U8) (value : Std.U64)
    (hcap : out.length + (specEncodeVarint (u64ToUInt64 value)).length ≤ Std.Usize.max) :
    push_varint out value ⦃ out' =>
      u8List out'.val = u8List out.val ++ specEncodeVarint (u64ToUInt64 value) ⦄ := by
  unfold push_varint
  have he := VSqlite.Proofs.Varint.encode_varint_refines_spec value (Array.repeat 9#usize 0#u8)
  step with he as ⟨ size, encoded1, hsize_len, henc_bytes ⟩
  have hle9 : size.val ≤ 9 := by
    rw [hsize_len, specEncodeVarint_length_eq]
    unfold varintEncodedLen; repeat (split <;> try omega)
  have hs := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := size } encoded1.to_slice (by scalar_tac)
  step with hs
  have hslen : out.length + s.length ≤ Std.Usize.max := by scalar_tac
  have hext := extend_from_slice_u8_spec out s hslen
  step with hext as ⟨ out', hout' ⟩
  rw [hout', u8List, List.map_append, ← u8List]
  congr 1
  rw [s_post]
  have hts : encoded1.to_slice.val = encoded1.val := by simp [Array.to_slice]
  rw [hts, list_slice_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact henc_bytes

/-- Exact specification for `encode_serial_types`. -/
theorem encode_serial_types_spec :
    ∀ (n : Nat) (values : Slice RecordValue) (out : alloc.vec.Vec Std.U8),
      values.length = n →
      (∀ v ∈ toSpecValues values.val, fitsSerialType v = true) →
      out.length + (serialsBytes (toSpecValues values.val)).length ≤ Std.Usize.max →
      encode_serial_types values out ⦃ res =>
        res.1 = core.result.Result.Ok () ∧
        u8List res.2.val = u8List out.val ++ serialsBytes (toSpecValues values.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro values out hlen _ _
    rw [encode_serial_types.eq_def]
    step
    have hb : b = true := by cases b <;> simp_all
    simp only [hb, ↓reduceIte, WP.spec_ok]
    have hnil : values.val = [] := List.eq_nil_of_length_eq_zero hlen
    simp [hnil, toSpecValues, serialsBytes]
  | succ k ih =>
    intro values out hlen hfit hcap
    rw [encode_serial_types.eq_def]
    step
    have hb : b = false := by cases b <;> simp_all
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    step -- rv ← Slice.index_usize values 0#usize
    have hcons : values.val = rv :: values.val.drop 1 := by
      rw [rv_post]; exact list_cons_of_nonempty values.val (by change values.length ≠ 0; omega)
    have hfit0 : fitsSerialType (toSpecValue rv) = true := by
      apply hfit
      rw [hcons]; simp [toSpecValues]
    have hv := value_serial_type_spec rv
    step with hv
    simp only [hfit0, ↓reduceIte] at r_post
    rcases r_post with ⟨val, rfl, hst_eq⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hlen_split : (serialsBytes (toSpecValues values.val)).length =
        (specEncodeVarint (u64ToUInt64 val)).length +
        (serialsBytes (toSpecValues (values.val.drop 1))).length := by
      rw [hcons, toSpecValues, List.map_cons, serialsBytes, List.flatMap_cons,
        List.length_append, hst_eq]; rfl
    have hpv := push_varint_spec out val (by omega)
    step with hpv
    step -- s ← Slice.index values { start := 1 }
    have hsval : s.val = values.val.drop 1 := s_post
    have hfit_rest : ∀ v ∈ toSpecValues s.val, fitsSerialType v = true := by
      intro v hv_mem
      apply hfit
      rw [hcons, toSpecValues, List.map_cons, List.mem_cons]
      exact Or.inr (hsval ▸ hv_mem)
    have hout1_len : out1.length = out.length + (specEncodeVarint (u64ToUInt64 val)).length := by
      have := congrArg List.length out1_post
      simp only [u8List, List.length_map, List.length_append] at this
      exact this
    have hslen : s.length = k := by
      change s.val.length = k
      rw [hsval, List.length_drop]; change values.length - 1 = k; omega
    have hrec := ih s out1 hslen hfit_rest (by rw [hsval, hout1_len]; omega)
    exact Aeneas.Std.WP.spec_mono hrec (fun res ⟨h1, h2⟩ => by
      refine ⟨h1, ?_⟩
      rw [h2, out1_post, List.append_assoc]
      congr 1
      rw [hcons]
      simp only [toSpecValues, List.map_cons, serialsBytes, List.flatMap_cons, hst_eq, hsval])

private theorem toLEBytes_cons {w : Nat} (hw : w > 0) (b : BitVec w) :
    b.toLEBytes = b.setWidth 8 :: ((b >>> 8).setWidth (w - 8)).toLEBytes := by
  rw [BitVec.toLEBytes]; simp [hw]

private theorem toLEBytes_zero (b : BitVec 0) : b.toLEBytes = [] := by
  rw [BitVec.toLEBytes]; simp

private theorem getLsbD_shift8_setWidth {w : Nat} (b : BitVec w) (k j : Nat) (h : j < k) :
    ((b >>> 8).setWidth k).getLsbD j = b.getLsbD (8 + j) := by
  simp [BitVec.getLsbD_ushiftRight, h]

private theorem u8_setWidth_eq (x : BitVec 64) (sh : Nat) (hsh : sh < 64) (h : BitVec 8)
    (heq : ∀ j : Nat, j < 8 → h.getLsbD j = x.getLsbD (sh + j)) :
    UInt8.ofBitVec h = ((UInt64.ofBitVec x) >>> (UInt64.ofNat sh)).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [heq j hj]
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  change x.getLsbD (sh + j) = (x >>> ((UInt64.ofNat sh).toBitVec % 64).toNat).getLsbD j
  rw [BitVec.getLsbD_ushiftRight]
  congr 1
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hsh]

private theorem toBEBytes_u64_eq (x : BitVec 64) :
    (BitVec.toBEBytes x).map UInt8.ofBitVec = u64ToBE (UInt64.ofBitVec x) := by
  unfold BitVec.toBEBytes u64ToBE
  rw [toLEBytes_cons (by omega), toLEBytes_cons (by omega), toLEBytes_cons (by omega),
      toLEBytes_cons (by omega), toLEBytes_cons (by omega), toLEBytes_cons (by omega),
      toLEBytes_cons (by omega), toLEBytes_cons (by omega), toLEBytes_zero]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))))))
  · exact u8_setWidth_eq x 56 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show 8 + j < 16 by omega, show 8 + (8 + j) < 24 by omega,
        show 8 + (8 + (8 + j)) < 32 by omega, show 8 + (8 + (8 + (8 + j))) < 40 by omega,
        show 8 + (8 + (8 + (8 + (8 + j)))) < 48 by omega,
        show 8 + (8 + (8 + (8 + (8 + (8 + j))))) < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 48 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 16 by omega, show 8 + j < 24 by omega, show 8 + (8 + j) < 32 by omega,
        show 8 + (8 + (8 + j)) < 40 by omega, show 8 + (8 + (8 + (8 + j))) < 48 by omega,
        show 8 + (8 + (8 + (8 + (8 + j)))) < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 40 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 24 by omega, show 8 + j < 32 by omega, show 8 + (8 + j) < 40 by omega,
        show 8 + (8 + (8 + j)) < 48 by omega, show 8 + (8 + (8 + (8 + j))) < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 32 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 32 by omega, show 8 + j < 40 by omega, show 8 + (8 + j) < 48 by omega,
        show 8 + (8 + (8 + j)) < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 24 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 40 by omega, show 8 + j < 48 by omega, show 8 + (8 + j) < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 16 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 48 by omega, show 8 + j < 56 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 8 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 56 by omega])
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

private theorem toBEBytes_i16_eq (x : BitVec 64) :
    (BitVec.toBEBytes (x.setWidth 16)).map UInt8.ofBitVec = (u64ToBE (UInt64.ofBitVec x)).drop 6 := by
  unfold BitVec.toBEBytes u64ToBE
  rw [toLEBytes_cons (by omega), toLEBytes_cons (by omega), toLEBytes_zero]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · exact u8_setWidth_eq x 8 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show 8 + j < 16 by omega])
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

private theorem toBEBytes_i32_eq (x : BitVec 64) :
    (BitVec.toBEBytes (x.setWidth 32)).map UInt8.ofBitVec = (u64ToBE (UInt64.ofBitVec x)).drop 4 := by
  unfold BitVec.toBEBytes u64ToBE
  rw [toLEBytes_cons (by omega), toLEBytes_cons (by omega), toLEBytes_cons (by omega),
      toLEBytes_cons (by omega), toLEBytes_zero]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
  · exact u8_setWidth_eq x 24 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show 8 + j < 16 by omega, show 8 + (8 + j) < 24 by omega,
        show 8 + (8 + (8 + j)) < 32 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 16 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 16 by omega, show 8 + j < 24 by omega, show 8 + (8 + j) < 32 by omega]
      congr 1; omega)
  · exact u8_setWidth_eq x 8 (by omega) _ (fun j hj => by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
        show j < 24 by omega, show 8 + j < 32 by omega])
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj]

/-- Exact specification for `encode_integer`. -/
theorem encode_integer_spec (out : alloc.vec.Vec Std.U8) (v : Std.I64) (st : Std.U64)
    (hst : st.val = integerSerialType (i64ToUInt64 v))
    (hcap : out.length + (Value.integer (i64ToUInt64 v)).payload.length ≤ Std.Usize.max) :
    encode_integer out v st ⦃ out' =>
      u8List out'.val = u8List out.val ++ (Value.integer (i64ToUInt64 v)).payload ⦄ := by
  have hcases : st.val = 8 ∨ st.val = 9 ∨ st.val = 1 ∨ st.val = 2 ∨ st.val = 3 ∨
      st.val = 4 ∨ st.val = 5 ∨ st.val = 6 := by
    rw [hst]; exact integerSerialType_cases (i64ToUInt64 v)
  rcases hcases with h | h | h | h | h | h | h | h
  · have : st = 8#u64 := UScalar.eq_of_val_eq h; subst this
    change ok out ⦃ _ => _ ⦄
    simp only [WP.spec_ok, Value.payload, ← hst, show (8#u64).val = 8 by rfl, List.append_nil]
  · have : st = 9#u64 := UScalar.eq_of_val_eq h; subst this
    change ok out ⦃ _ => _ ⦄
    simp only [WP.spec_ok, Value.payload, ← hst, show (9#u64).val = 9 by rfl, List.append_nil]
  · have : st = 1#u64 := UScalar.eq_of_val_eq h; subst this
    change (do let i ← lift (IScalar.hcast .U8 v); alloc.vec.Vec.push out i) ⦃ _ => _ ⦄
    have hlt : out.length < Std.Usize.max := by
      simp only [Value.payload, ← hst, show (1#u64).val = 1 by rfl, List.length_singleton] at hcap; omega
    step -- i
    step as ⟨ out', hout' ⟩ -- push
    simp only [Value.payload, ← hst, show (1#u64).val = 1 by rfl, hout', u8List, List.map_append,
      List.map_singleton]
    congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; rw [i_post]
    apply BitVec.eq_of_getElem_eq; intro j hj
    change (v.bv.signExtend 8)[j] = (v.bv.setWidth 8)[j]
    simp [BitVec.getElem_signExtend, show j < 64 by omega]
  · have : st = 2#u64 := UScalar.eq_of_val_eq h; subst this
    change (do
      let i ← lift (IScalar.cast .I16 v)
      let a ← lift (core.num.I16.to_be_bytes i)
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ _ => _ ⦄
    have hlen2 : (Value.integer (i64ToUInt64 v)).payload.length = 2 := by
      simp [Value.payload, ← hst, u64ToBE]
    step; step; step
    have hcap' : out.length + s.length ≤ Std.Usize.max := by scalar_tac
    have hext := extend_from_slice_u8_spec out s hcap'
    step with hext as ⟨ out', hout' ⟩
    simp only [Value.payload, ← hst, show (2#u64).val = 2 by rfl, hout', u8List, List.map_append]
    congr 1
    have hsval : s.val = a.val := by rw [s_post]; simp [Array.to_slice]
    rw [hsval, a_post, List.map_map]
    have hi_bv : i.bv = v.bv.setWidth 16 := by
      rw [i_post]
      apply BitVec.eq_of_getElem_eq; intro j hj
      change (v.bv.signExtend 16)[j] = (v.bv.setWidth 16)[j]
      simp [BitVec.getElem_signExtend, show j < 64 by omega]
    rw [hi_bv]; exact toBEBytes_i16_eq v.bv
  · have : st = 3#u64 := UScalar.eq_of_val_eq h; subst this
    change (do
      let a ← lift (core.num.I64.to_be_bytes v)
      let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a { start := 5#usize }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ _ => _ ⦄
    have hlen3 : (Value.integer (i64ToUInt64 v)).payload.length = 3 := by
      simp [Value.payload, ← hst, u64ToBE]
    step -- a
    have hs := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 5#usize } a.to_slice (by scalar_tac)
    step with hs
    have hcap' : out.length + s.length ≤ Std.Usize.max := by scalar_tac
    have hext := extend_from_slice_u8_spec out s hcap'
    step with hext as ⟨ out', hout' ⟩
    simp only [Value.payload, ← hst, show (3#u64).val = 3 by rfl, hout', u8List, List.map_append]
    congr 1
    rw [s_post]
    have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
    rw [hts, List.map_drop, a_post, List.map_map]
    exact congrArg (List.drop 5) (toBEBytes_u64_eq v.bv)
  · have : st = 4#u64 := UScalar.eq_of_val_eq h; subst this
    change (do
      let i ← lift (IScalar.cast .I32 v)
      let a ← lift (core.num.I32.to_be_bytes i)
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ _ => _ ⦄
    have hlen4 : (Value.integer (i64ToUInt64 v)).payload.length = 4 := by
      simp [Value.payload, ← hst, u64ToBE]
    step; step; step
    have hcap' : out.length + s.length ≤ Std.Usize.max := by scalar_tac
    have hext := extend_from_slice_u8_spec out s hcap'
    step with hext as ⟨ out', hout' ⟩
    simp only [Value.payload, ← hst, show (4#u64).val = 4 by rfl, hout', u8List, List.map_append]
    congr 1
    have hsval : s.val = a.val := by rw [s_post]; simp [Array.to_slice]
    rw [hsval, a_post, List.map_map]
    have hi_bv : i.bv = v.bv.setWidth 32 := by
      rw [i_post]
      apply BitVec.eq_of_getElem_eq; intro j hj
      change (v.bv.signExtend 32)[j] = (v.bv.setWidth 32)[j]
      simp [BitVec.getElem_signExtend, show j < 64 by omega]
    rw [hi_bv]; exact toBEBytes_i32_eq v.bv
  · have : st = 5#u64 := UScalar.eq_of_val_eq h; subst this
    change (do
      let a ← lift (core.num.I64.to_be_bytes v)
      let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a { start := 2#usize }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ _ => _ ⦄
    have hlen6 : (Value.integer (i64ToUInt64 v)).payload.length = 6 := by
      simp [Value.payload, ← hst, u64ToBE]
    step -- a
    have hs := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 2#usize } a.to_slice (by scalar_tac)
    step with hs
    have hcap' : out.length + s.length ≤ Std.Usize.max := by scalar_tac
    have hext := extend_from_slice_u8_spec out s hcap'
    step with hext as ⟨ out', hout' ⟩
    simp only [Value.payload, ← hst, show (5#u64).val = 5 by rfl, hout', u8List, List.map_append]
    congr 1
    rw [s_post]
    have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
    rw [hts, List.map_drop, a_post, List.map_map]
    exact congrArg (List.drop 2) (toBEBytes_u64_eq v.bv)
  · have : st = 6#u64 := UScalar.eq_of_val_eq h; subst this
    change (do
      let a ← lift (core.num.I64.to_be_bytes v)
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ _ => _ ⦄
    have hlen8 : (Value.integer (i64ToUInt64 v)).payload.length = 8 := by
      simp [Value.payload, ← hst, u64ToBE]
    step; step
    have hcap' : out.length + s.length ≤ Std.Usize.max := by scalar_tac
    have hext := extend_from_slice_u8_spec out s hcap'
    step with hext as ⟨ out', hout' ⟩
    simp only [Value.payload, ← hst, show (6#u64).val = 6 by rfl, hout', u8List, List.map_append]
    congr 1
    have hsval : s.val = a.val := by rw [s_post]; simp [Array.to_slice]
    rw [hsval, a_post, List.map_map]
    exact toBEBytes_u64_eq v.bv

/-- Exact specification for `encode_values`. -/
theorem encode_values_spec :
    ∀ (n : Nat) (values : Slice RecordValue) (out : alloc.vec.Vec Std.U8),
      values.length = n →
      out.length + (payloadBytes (toSpecValues values.val)).length ≤ Std.Usize.max →
      encode_values values out ⦃ res =>
        res.1 = core.result.Result.Ok () ∧
        u8List res.2.val = u8List out.val ++ payloadBytes (toSpecValues values.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro values out hlen _
    rw [encode_values.eq_def]
    step
    have hb : b = true := by cases b <;> simp_all
    simp only [hb, ↓reduceIte, WP.spec_ok]
    have hnil : values.val = [] := List.eq_nil_of_length_eq_zero hlen
    simp [hnil, toSpecValues, payloadBytes]
  | succ k ih =>
    intro values out hlen hcap
    rw [encode_values.eq_def]
    step
    have hb : b = false := by cases b <;> simp_all
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    step -- rv ← Slice.index_usize values 0#usize
    have hcons : values.val = rv :: values.val.drop 1 := by
      rw [rv_post]; exact list_cons_of_nonempty values.val (by change values.length ≠ 0; omega)
    have hlen_split : (payloadBytes (toSpecValues values.val)).length =
        (toSpecValue rv).payload.length +
        (payloadBytes (toSpecValues (values.val.drop 1))).length := by
      rw [hcons, toSpecValues, List.map_cons, payloadBytes, List.flatMap_cons, List.length_append]; rfl
    have hout1_spec :
        (match rv with
        | RecordValue.Null => ok out
        | RecordValue.Integer v => do
            let i ← integer_serial_type v
            encode_integer out v i
        | RecordValue.Real bits => do
            let a ← lift (core.num.U64.to_be_bytes bits)
            let s ← lift (Array.to_slice a)
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        | RecordValue.Blob bytes =>
            let s := alloc.vec.Vec.deref bytes
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        | RecordValue.Text bytes =>
            let s := alloc.vec.Vec.deref bytes
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ out1 =>
          u8List out1.val = u8List out.val ++ (toSpecValue rv).payload ⦄ := by
      cases rv with
      | Null => simp [WP.spec_ok, toSpecValue, Value.payload]
      | Integer v =>
        have hi := integer_serial_type_spec v
        step with hi as ⟨ i, i_post ⟩
        exact encode_integer_spec out v i i_post (by simp [toSpecValue] at hlen_split; omega)
      | Real bits =>
        have hlen8 : (toSpecValue (RecordValue.Real bits)).payload.length = 8 := by
          simp [toSpecValue, Value.payload, u64ToBE]
        step as ⟨ a, a_post ⟩
        step as ⟨ s, s_post ⟩
        have hslen : s.length = 8 := by
          change s.val.length = 8; rw [s_post]; simp [Array.to_slice]
        have hcap' : out.length + s.length ≤ Std.Usize.max := by omega
        have hext := extend_from_slice_u8_spec out s hcap'
        step with hext as ⟨ out', hout' ⟩
        simp only [hout', u8List, List.map_append, toSpecValue, Value.payload]
        congr 1
        have hsval : s.val = a.val := by rw [s_post]; simp [Array.to_slice]
        rw [hsval, a_post, List.map_map]
        exact toBEBytes_u64_eq bits.bv
      | Blob bytes =>
        have hblen : bytes.length = (toSpecValue (RecordValue.Blob bytes)).payload.length := by
          simp [toSpecValue, Value.payload, u8List]
        have hderef : (alloc.vec.Vec.deref bytes).val = bytes.val := by simp [alloc.vec.Vec.deref]
        have hcap' : out.length + (alloc.vec.Vec.deref bytes).length ≤ Std.Usize.max := by
          have : (alloc.vec.Vec.deref bytes).length = bytes.length := by
            simp [alloc.vec.Vec.deref]
          omega
        have hext := extend_from_slice_u8_spec out (alloc.vec.Vec.deref bytes) hcap'
        step with hext as ⟨ out', hout' ⟩
        simp only [hout', hderef, u8List, List.map_append, toSpecValue, Value.payload]
      | Text bytes =>
        have hblen : bytes.length = (toSpecValue (RecordValue.Text bytes)).payload.length := by
          simp [toSpecValue, Value.payload, u8List]
        have hderef : (alloc.vec.Vec.deref bytes).val = bytes.val := by simp [alloc.vec.Vec.deref]
        have hcap' : out.length + (alloc.vec.Vec.deref bytes).length ≤ Std.Usize.max := by
          have : (alloc.vec.Vec.deref bytes).length = bytes.length := by
            simp [alloc.vec.Vec.deref]
          omega
        have hext := extend_from_slice_u8_spec out (alloc.vec.Vec.deref bytes) hcap'
        step with hext as ⟨ out', hout' ⟩
        simp only [hout', hderef, u8List, List.map_append, toSpecValue, Value.payload]
    step with hout1_spec
    step -- s ← Slice.index values { start := 1 }
    have hsval : s.val = values.val.drop 1 := s_post
    have hout1_len : out1.length = out.length + (toSpecValue rv).payload.length := by
      have := congrArg List.length out1_post
      simp only [u8List, List.length_map, List.length_append] at this
      exact this
    have hslen : s.length = k := by
      change s.val.length = k
      rw [hsval, List.length_drop]; change values.length - 1 = k; omega
    have hrec := ih s out1 hslen (by rw [hsval, hout1_len]; omega)
    exact Aeneas.Std.WP.spec_mono hrec (fun res ⟨h1, h2⟩ => by
      refine ⟨h1, ?_⟩
      rw [h2, out1_post, List.append_assoc]
      congr 1
      rw [hcons]
      simp only [toSpecValues, List.map_cons, payloadBytes, List.flatMap_cons, hsval])

/-- Exact specification for `record_header_size`. -/
theorem record_header_size_spec (serial_len : Std.Usize) :
    record_header_size serial_len ⦃ r =>
      ∀ h, r = core.result.Result.Ok h → h.val = headerSize serial_len.val ⦄ := by
  unfold record_header_size headerSize
  step -- s ← UScalar.cast .U64 serial_len
  have hs_val : s.val = serial_len.val := by rw [s_post, usize_cast_u64_val]
  have hcheck : ∀ (size_len : Std.Usize) (k : Nat), size_len.val = k →
      (do
        let o ← lift (Usize.checked_add serial_len size_len)
        core.option.Option.ok_or o Error.Corrupt) ⦃ r =>
        ∀ h, r = core.result.Result.Ok h → h.val = serial_len.val + k ⦄ := by
    intro size_len k hk
    step -- o ← Usize.checked_add
    simp only [core.option.Option.ok_or]
    cases ho : o with
    | none => simp only [WP.spec_ok]; intro _ hok; cases hok
    | some x =>
      simp only [WP.spec_ok]; intro h hok; cases hok
      rw [ho] at o_post
      have hx : x.val = serial_len.val + size_len.val := o_post.2.1
      omega
  split
  · have h1 : serial_len.val ≤ 0x7e := by scalar_tac
    simp only [h1, ↓reduceIte, bind_ok]; exact hcheck 1#usize 1 rfl
  · have h1 : ¬(serial_len.val ≤ 0x7e) := by scalar_tac
    simp only [h1, ↓reduceIte]
    split
    · have h2 : serial_len.val ≤ 0x3ffd := by scalar_tac
      simp only [h2, ↓reduceIte, bind_ok]; exact hcheck 2#usize 2 rfl
    · have h2 : ¬(serial_len.val ≤ 0x3ffd) := by scalar_tac
      simp only [h2, ↓reduceIte]
      split
      · have h3 : serial_len.val ≤ 0x1ffffc := by scalar_tac
        simp only [h3, ↓reduceIte, bind_ok]; exact hcheck 3#usize 3 rfl
      · have h3 : ¬(serial_len.val ≤ 0x1ffffc) := by scalar_tac
        simp only [h3, ↓reduceIte]
        split
        · have h4 : serial_len.val ≤ 0x0ffffffb := by scalar_tac
          simp only [h4, ↓reduceIte, bind_ok]; exact hcheck 4#usize 4 rfl
        · have h4 : ¬(serial_len.val ≤ 0x0ffffffb) := by scalar_tac
          simp only [h4, ↓reduceIte]
          split
          · have h5 : serial_len.val ≤ 0x07fffffffa := by scalar_tac
            simp only [h5, ↓reduceIte, bind_ok]; exact hcheck 5#usize 5 rfl
          · have h5 : ¬(serial_len.val ≤ 0x07fffffffa) := by scalar_tac
            simp only [h5, ↓reduceIte]
            split
            · have h6 : serial_len.val ≤ 0x03fffffffff9 := by scalar_tac
              simp only [h6, ↓reduceIte, bind_ok]; exact hcheck 6#usize 6 rfl
            · have h6 : ¬(serial_len.val ≤ 0x03fffffffff9) := by scalar_tac
              simp only [h6, ↓reduceIte]
              split
              · have h7 : serial_len.val ≤ 0x01fffffffffff8 := by scalar_tac
                simp only [h7, ↓reduceIte, bind_ok]; exact hcheck 7#usize 7 rfl
              · have h7 : ¬(serial_len.val ≤ 0x01fffffffffff8) := by scalar_tac
                simp only [h7, ↓reduceIte]
                split
                · have h8 : serial_len.val ≤ 0x00fffffffffffff7 := by scalar_tac
                  simp only [h8, ↓reduceIte, bind_ok]; exact hcheck 8#usize 8 rfl
                · have h8 : ¬(serial_len.val ≤ 0x00fffffffffffff7) := by scalar_tac
                  simp only [h8, ↓reduceIte, bind_ok]; exact hcheck 9#usize 9 rfl

theorem specEncodeVarint_headerSize_len (s : Nat) (hlt : headerSize s < 2^64) :
    (specEncodeVarint (UInt64.ofNat (headerSize s))).length = headerSize s - s := by
  rw [specEncodeVarint_length_eq]
  have hnat : (UInt64.ofNat (headerSize s)).toNat = headerSize s := by
    change headerSize s % 2^64 = headerSize s
    exact Nat.mod_eq_of_lt hlt
  have hle : ∀ a b : UInt64, (a ≤ b) ↔ (a.toNat ≤ b.toNat) := fun _ _ => Iff.rfl
  have c_7f : (0x7f : UInt64).toNat = 0x7f := rfl
  have c_3fff : (0x3fff : UInt64).toNat = 0x3fff := rfl
  have c_1fffff : (0x1fffff : UInt64).toNat = 0x1fffff := rfl
  have c_0fffffff : (0x0fffffff : UInt64).toNat = 0x0fffffff := rfl
  have c_07ffffffff : (0x07ffffffff : UInt64).toNat = 0x07ffffffff := rfl
  have c_03ffffffffff : (0x03ffffffffff : UInt64).toNat = 0x03ffffffffff := rfl
  have c_01ffffffffffff : (0x01ffffffffffff : UInt64).toNat = 0x01ffffffffffff := rfl
  have c_00ffffffffffffff : (0x00ffffffffffffff : UInt64).toNat = 0x00ffffffffffffff := rfl
  unfold varintEncodedLen
  by_cases c1 : s ≤ 0x7e
  · have hhs : headerSize s = s + 1 := by unfold headerSize; simp [c1]
    have h1 : UInt64.ofNat (headerSize s) ≤ 0x7f := by rw [hle, hnat, c_7f, hhs]; omega
    simp only [h1, ↓reduceIte]; omega
  · by_cases c2 : s ≤ 0x3ffd
    · have hhs : headerSize s = s + 2 := by unfold headerSize; simp [c1, c2]
      have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
      have h2 : UInt64.ofNat (headerSize s) ≤ 0x3fff := by rw [hle, hnat, c_3fff, hhs]; omega
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases c3 : s ≤ 0x1ffffc
      · have hhs : headerSize s = s + 3 := by unfold headerSize; simp [c1, c2, c3]
        have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
        have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
        have h3 : UInt64.ofNat (headerSize s) ≤ 0x1fffff := by rw [hle, hnat, c_1fffff, hhs]; omega
        simp only [h1, h2, h3, ↓reduceIte]; omega
      · by_cases c4 : s ≤ 0x0ffffffb
        · have hhs : headerSize s = s + 4 := by unfold headerSize; simp [c1, c2, c3, c4]
          have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
          have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
          have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
          have h4 : UInt64.ofNat (headerSize s) ≤ 0x0fffffff := by rw [hle, hnat, c_0fffffff, hhs]; omega
          simp only [h1, h2, h3, h4, ↓reduceIte]; omega
        · by_cases c5 : s ≤ 0x07fffffffa
          · have hhs : headerSize s = s + 5 := by unfold headerSize; simp [c1, c2, c3, c4, c5]
            have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
            have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
            have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
            have h4 : ¬(UInt64.ofNat (headerSize s) ≤ 0x0fffffff) := by rw [hle, hnat, c_0fffffff, hhs]; omega
            have h5 : UInt64.ofNat (headerSize s) ≤ 0x07ffffffff := by rw [hle, hnat, c_07ffffffff, hhs]; omega
            simp only [h1, h2, h3, h4, h5, ↓reduceIte]; omega
          · by_cases c6 : s ≤ 0x03fffffffff9
            · have hhs : headerSize s = s + 6 := by unfold headerSize; simp [c1, c2, c3, c4, c5, c6]
              have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
              have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
              have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
              have h4 : ¬(UInt64.ofNat (headerSize s) ≤ 0x0fffffff) := by rw [hle, hnat, c_0fffffff, hhs]; omega
              have h5 : ¬(UInt64.ofNat (headerSize s) ≤ 0x07ffffffff) := by rw [hle, hnat, c_07ffffffff, hhs]; omega
              have h6 : UInt64.ofNat (headerSize s) ≤ 0x03ffffffffff := by rw [hle, hnat, c_03ffffffffff, hhs]; omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; omega
            · by_cases c7 : s ≤ 0x01fffffffffff8
              · have hhs : headerSize s = s + 7 := by unfold headerSize; simp [c1, c2, c3, c4, c5, c6, c7]
                have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
                have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
                have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
                have h4 : ¬(UInt64.ofNat (headerSize s) ≤ 0x0fffffff) := by rw [hle, hnat, c_0fffffff, hhs]; omega
                have h5 : ¬(UInt64.ofNat (headerSize s) ≤ 0x07ffffffff) := by rw [hle, hnat, c_07ffffffff, hhs]; omega
                have h6 : ¬(UInt64.ofNat (headerSize s) ≤ 0x03ffffffffff) := by rw [hle, hnat, c_03ffffffffff, hhs]; omega
                have h7 : UInt64.ofNat (headerSize s) ≤ 0x01ffffffffffff := by rw [hle, hnat, c_01ffffffffffff, hhs]; omega
                simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]; omega
              · by_cases c8 : s ≤ 0x00fffffffffffff7
                · have hhs : headerSize s = s + 8 := by unfold headerSize; simp [c1, c2, c3, c4, c5, c6, c7, c8]
                  have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
                  have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
                  have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
                  have h4 : ¬(UInt64.ofNat (headerSize s) ≤ 0x0fffffff) := by rw [hle, hnat, c_0fffffff, hhs]; omega
                  have h5 : ¬(UInt64.ofNat (headerSize s) ≤ 0x07ffffffff) := by rw [hle, hnat, c_07ffffffff, hhs]; omega
                  have h6 : ¬(UInt64.ofNat (headerSize s) ≤ 0x03ffffffffff) := by rw [hle, hnat, c_03ffffffffff, hhs]; omega
                  have h7 : ¬(UInt64.ofNat (headerSize s) ≤ 0x01ffffffffffff) := by rw [hle, hnat, c_01ffffffffffff, hhs]; omega
                  have h8 : UInt64.ofNat (headerSize s) ≤ 0x00ffffffffffffff := by rw [hle, hnat, c_00ffffffffffffff, hhs]; omega
                  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; omega
                · have hhs : headerSize s = s + 9 := by unfold headerSize; simp [c1, c2, c3, c4, c5, c6, c7, c8]
                  have h1 : ¬(UInt64.ofNat (headerSize s) ≤ 0x7f) := by rw [hle, hnat, c_7f, hhs]; omega
                  have h2 : ¬(UInt64.ofNat (headerSize s) ≤ 0x3fff) := by rw [hle, hnat, c_3fff, hhs]; omega
                  have h3 : ¬(UInt64.ofNat (headerSize s) ≤ 0x1fffff) := by rw [hle, hnat, c_1fffff, hhs]; omega
                  have h4 : ¬(UInt64.ofNat (headerSize s) ≤ 0x0fffffff) := by rw [hle, hnat, c_0fffffff, hhs]; omega
                  have h5 : ¬(UInt64.ofNat (headerSize s) ≤ 0x07ffffffff) := by rw [hle, hnat, c_07ffffffff, hhs]; omega
                  have h6 : ¬(UInt64.ofNat (headerSize s) ≤ 0x03ffffffffff) := by rw [hle, hnat, c_03ffffffffff, hhs]; omega
                  have h7 : ¬(UInt64.ofNat (headerSize s) ≤ 0x01ffffffffffff) := by rw [hle, hnat, c_01ffffffffffff, hhs]; omega
                  have h8 : ¬(UInt64.ofNat (headerSize s) ≤ 0x00ffffffffffffff) := by rw [hle, hnat, c_00ffffffffffffff, hhs]; omega
                  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; omega

/-- Exact canonical refinement of Aeneas-generated `encode_record` against
    human-owned `VSqlite.Specs.Record.encode`. -/
theorem encode_record_refines_spec (values : Slice RecordValue) :
    encode_record values ⦃ r =>
      ∀ out, r = core.result.Result.Ok out →
        (∀ v ∈ toSpecValues values.val, fitsSerialType v = true) ∧
        headerSize (serialsBytes (toSpecValues values.val)).length ≤ Std.Usize.max ∧
        u8List out.val = encode (toSpecValues values.val) ⦄ := by
  unfold encode_record
  have hsl := serial_types_len_spec values.length values rfl
  step with hsl
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok]
    step*
  | Ok p =>
    rcases p with ⟨serial_len, payload_len⟩
    rcases r_post serial_len payload_len rfl with ⟨hfit, hser_len, hpay_len⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hhs := record_header_size_spec serial_len
    step with hhs as ⟨ r1, r1_post ⟩
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok]
      step*
    | Ok val1 =>
      have hval1 : val1.val = headerSize (serialsBytes (toSpecValues values.val)).length := by
        rw [← hser_len]; exact r1_post val1 rfl
      simp only [bind_ok]
      step -- o ← Usize.checked_add val1 payload_len
      cases ho : o with
      | none =>
        simp only [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok]
        step*
      | some total_len =>
        have htotal : total_len.val = val1.val + payload_len.val := by
          rw [ho] at o_post
          exact o_post.2.1
        simp only [core.option.Option.ok_or, bind_ok]
        step -- i ← UScalar.cast .U64 val1
        have hi_val : i.val = headerSize (serialsBytes (toSpecValues values.val)).length := by
          rw [i_post, usize_cast_u64_val, hval1]
        have hval1_le : val1.val ≤ Std.Usize.max := by scalar_tac
        have htotal_le : total_len.val ≤ Std.Usize.max := by scalar_tac
        have hlt64 : headerSize (serialsBytes (toSpecValues values.val)).length < 2^64 := by
          have h2 : Std.Usize.max < 2^64 := by
            cases System.Platform.numBits_eq <;> simp [Std.Usize.max, Usize.numBits, *]
          omega
        have hi_ui64 : u64ToUInt64 i = UInt64.ofNat (headerSize (serialsBytes (toSpecValues values.val)).length) := by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change i.val = (UInt64.ofNat (headerSize (serialsBytes (toSpecValues values.val)).length)).toNat
          rw [hi_val]
          change headerSize (serialsBytes (toSpecValues values.val)).length =
            headerSize (serialsBytes (toSpecValues values.val)).length % 2^64
          exact (Nat.mod_eq_of_lt hlt64).symm
        have hvar_len : (specEncodeVarint (u64ToUInt64 i)).length =
            headerSize (serialsBytes (toSpecValues values.val)).length -
            (serialsBytes (toSpecValues values.val)).length := by
          rw [hi_ui64]
          exact specEncodeVarint_headerSize_len _ hlt64
        have hhs_ge : (serialsBytes (toSpecValues values.val)).length ≤
            headerSize (serialsBytes (toSpecValues values.val)).length := by
          unfold headerSize; dsimp only; omega
        have hcap1 : (alloc.vec.Vec.with_capacity Std.U8 total_len).length +
            (specEncodeVarint (u64ToUInt64 i)).length ≤ Std.Usize.max := by
          have hwc : (alloc.vec.Vec.with_capacity Std.U8 total_len).length = 0 := rfl
          omega
        have hpv := push_varint_spec (alloc.vec.Vec.with_capacity Std.U8 total_len) i hcap1
        step with hpv
        have hout1_len : out1.length = (specEncodeVarint (u64ToUInt64 i)).length := by
          have := congrArg List.length out1_post
          simp only [u8List, List.length_map, List.length_append] at this
          have hwc : (alloc.vec.Vec.with_capacity Std.U8 total_len).val = [] := rfl
          rw [hwc] at this; simp at this; exact this
        have hcap2 : out1.length + (serialsBytes (toSpecValues values.val)).length ≤ Std.Usize.max := by
          omega
        have hest := encode_serial_types_spec values.length values out1 rfl hfit hcap2
        step with hest as ⟨ r3, out2, hr3, hout2 ⟩
        rw [hr3]
        simp only [bind_ok]
        have hout2_len : out2.length = val1.val := by
          have := congrArg List.length hout2
          simp only [u8List, List.length_map, List.length_append] at this
          change out2.val.length = val1.val
          have : out1.val.length = out1.length := rfl
          omega
        have hcap3 : out2.length + (payloadBytes (toSpecValues values.val)).length ≤ Std.Usize.max := by
          omega
        have hev := encode_values_spec values.length values out2 rfl hcap3
        step with hev as ⟨ r4, out3, hr4, hout3 ⟩
        rw [hr4]
        simp only [bind_ok, WP.spec_ok]
        intro out' hok; cases hok
        refine ⟨hfit, ?_, ?_⟩
        · rw [← hval1]; exact hval1_le
        · have hwc : u8List (alloc.vec.Vec.with_capacity Std.U8 total_len).val = [] := rfl
          rw [hout3, hout2, out1_post, hwc, List.nil_append, hi_ui64]
          rfl

/-- The translated Rust record encoder never panics, traps arithmetic, or
    diverges on any value slice; length overflows are returned as `Error::Corrupt`. -/
theorem encode_record_total (values : Slice RecordValue) :
    Returns (encode_record values) :=
  returns_of_spec (encode_record_refines_spec values)

end VSqlite.Proofs.Record

