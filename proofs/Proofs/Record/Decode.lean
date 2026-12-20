/-
  Formal proofs for SQLite3 record serial-type and payload codecs.
  Directly verifies the Aeneas-translated Rust functions in `vsqlite_core.record`
  (`Proofs.Generated.VsqliteCore`) against `VSqlite.Specs.Record`.
-/
import Aeneas
import Specs.Record
import Proofs.Generated.VsqliteCore
import Proofs.Varint

open Aeneas Aeneas.Std Result
open vsqlite_core vsqlite_core.record
open VSqlite.Specs VSqlite.Specs.Record
open VSqlite.Proofs.Varint (u8ToUInt8 u64ToUInt64)

namespace VSqlite.Proofs.Record

/-! ### Section 1: Abstraction functions & injectivity -/

/-- A computation has a normal return value (not a panic, allocation failure,
    arithmetic trap, or divergence). -/
def Returns {α : Type} (r : Result α) : Prop := ∃ x, r = .ok x

/-- Convert a list of Aeneas `Std.U8` bytes to Lean `UInt8` bytes. -/
def u8List (bs : List Std.U8) : List UInt8 := bs.map u8ToUInt8

/-- Convert an Aeneas `Std.I64` to its two's-complement `UInt64` bit pattern. -/
def i64ToUInt64 (v : Std.I64) : UInt64 := UInt64.ofBitVec v.bv

/-- Map a translated Rust `RecordValue` to its abstract `Specs.Record.Value`. -/
def toSpecValue : RecordValue → Value
  | .Null => .null
  | .Integer v => .integer (i64ToUInt64 v)
  | .Real bits => .real (u64ToUInt64 bits)
  | .Blob bs => .blob (u8List bs.val)
  | .Text bs => .text (u8List bs.val)

/-- Map a list of translated Rust `RecordValue`s to abstract `Value`s. -/
def toSpecValues (vs : List RecordValue) : List Value := vs.map toSpecValue

theorem u8ToUInt8_injective : Function.Injective u8ToUInt8 := by
  intro a b h
  cases a; cases b
  congr
  exact congrArg UInt8.toBitVec h

theorem u8List_injective : Function.Injective u8List :=
  List.map_injective_iff.2 u8ToUInt8_injective

private theorem listN_toList_length {α : Type} {n : Nat} (a : Data.ListN.ListN α n) :
    a.toList.length = n := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]

private theorem listN_eq_of_toList_eq {α : Type} {n : Nat} {a b : Data.ListN.ListN α n}
    (h : a.toList = b.toList) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rw [ih htail]

private theorem vec_eq_of_val_eq {α : Type} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b := by
  rcases a with ⟨⟨la, lna, ba⟩⟩
  rcases b with ⟨⟨lb, lnb, bb⟩⟩
  simp only [alloc.vec.Vec.val, Slice.val] at h
  have hlen : la = lb := by
    have ha := listN_toList_length lna
    have hb := listN_toList_length lnb
    have := congrArg List.length h
    omega
  subst hlen
  congr
  exact listN_eq_of_toList_eq h

theorem toSpecValue_injective : Function.Injective toSpecValue := by
  intro a b h
  cases a <;> cases b <;> simp [toSpecValue] at h
  · rfl
  · rename_i v1 v2
    cases v1; cases v2; congr; exact congrArg UInt64.toBitVec h
  · rename_i v1 v2
    cases v1; cases v2; congr; exact congrArg UInt64.toBitVec h
  · exact congrArg RecordValue.Blob (vec_eq_of_val_eq (u8List_injective h))
  · exact congrArg RecordValue.Text (vec_eq_of_val_eq (u8List_injective h))

theorem toSpecValues_injective : Function.Injective toSpecValues :=
  List.map_injective_iff.2 toSpecValue_injective

/-! ### Section 2: Platform-independent `Usize` lemmas & serial-type classification -/

private theorem usize_max_ge_8 : 8 ≤ Std.Usize.max := by
  cases System.Platform.numBits_eq <;> simp [Std.Usize.max, Usize.numBits, *]

private theorem usize_max_cast_u64_val :
    (UScalar.cast .U64 core.num.Usize.MAX).val = Std.Usize.max := by
  rw [UScalar.cast_val_eq]
  cases System.Platform.numBits_eq <;> simp [core.num.Usize.MAX, Std.Usize.max, Usize.numBits, *]

private theorem u64_cast_usize_val (n : Std.U64) (h : n.val ≤ Std.Usize.max) :
    (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_eq]
  have hlt : n.val < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [Std.Usize.max, Usize.numBits, *] at h ⊢ <;> omega
  exact Nat.mod_eq_of_lt hlt

theorem usize_cast_u64_val (n : Std.Usize) :
    (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  have hlt : n.val < 2 ^ 64 := by
    have := n.hBounds
    cases System.Platform.numBits_eq <;> simp [*] at this ⊢ <;> omega
  exact Nat.mod_eq_of_lt hlt

/-- Total, exact serial-type classification on the translated Rust function. -/
theorem serial_type_content_size_spec (st : Std.U64) :
    serial_type_content_size st ⦃ r =>
      match serialContentSize st.val with
      | none => r = core.result.Result.Err Error.Corrupt
      | some n =>
          if n ≤ Std.Usize.max then
            ∃ n', r = core.result.Result.Ok n' ∧ n'.val = n
          else
            r = core.result.Result.Err Error.Corrupt ⦄ := by
  have hmax8 : 8 ≤ Std.Usize.max := usize_max_ge_8
  unfold serial_type_content_size serialContentSize
  step*
  simp_all; try omega
  · by_cases hi : i = 0#u64
    · simp only [hi, ↓reduceIte, bind_ok]
      have hmod : st.val % 2 = 0 := by
        have h2 : i.val = 0 := by rw [hi]; rfl
        omega
      simp only [hmod, ↓reduceIte]
      step*
      · have hgt : ¬((st.val - 12) / 2 ≤ Std.Usize.max) := by
          have := usize_max_cast_u64_val
          rw [← i2_post] at this
          omega
        simp [hgt]
      · have hle : (st.val - 12) / 2 ≤ Std.Usize.max := by
          have := usize_max_cast_u64_val
          rw [← i2_post] at this
          omega
        simp only [hle, ↓reduceIte]
        refine ⟨i3, rfl, ?_⟩
        rw [i3_post, u64_cast_usize_val n (by omega)]
        omega
    · have hmod : ¬(st.val % 2 = 0) := by
        have h2 : i.val ≠ 0 := fun h0 => hi (UScalar.eq_of_val_eq h0)
        omega
      simp only [hi, ↓reduceIte, bind_ok, hmod]
      step*
      · have hgt : ¬((st.val - 13) / 2 ≤ Std.Usize.max) := by
          have := usize_max_cast_u64_val
          rw [← i2_post] at this
          omega
        simp [hgt]
      · have hle : (st.val - 13) / 2 ≤ Std.Usize.max := by
          have := usize_max_cast_u64_val
          rw [← i2_post] at this
          omega
        simp only [hle, ↓reduceIte]
        refine ⟨i3, rfl, ?_⟩
        rw [i3_post, u64_cast_usize_val n (by omega)]
        omega

/-- The exact reserved types 10 and 11 are rejected by the translated Rust classifier. -/
theorem reserved_serial_types_rejected (st : Std.U64) (h : st = 10#u64 ∨ st = 11#u64) :
    serial_type_content_size st ⦃ r => r = core.result.Result.Err Error.Corrupt ⦄ := by
  rcases h with rfl | rfl <;> unfold serial_type_content_size <;> simp

/-- Canonical minimal integer classification on the translated Rust function. -/
theorem integer_serial_type_spec (value : Std.I64) :
    integer_serial_type value ⦃ st =>
      st.val = integerSerialType (i64ToUInt64 value) ⦄ := by
  have hval : signedBits (i64ToUInt64 value) = value.val := rfl
  unfold integer_serial_type integerSerialType
  rw [hval]
  step*

/-! ### Section 3: Bit-level big-endian & sign-extension lemmas and readers -/

private theorem bv_getLsbD_false_of_ge {w : Nat} (x : BitVec w) {j : Nat} (hj : w ≤ j) :
    x.getLsbD j = false := by
  simp [BitVec.getLsbD,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj))]

private theorem fromLEBytes_getLsbD (l : List (BitVec 8)) :
    ∀ j : Nat,
      (BitVec.fromLEBytes l).getLsbD j =
        if h : j / 8 < l.length then (l[j / 8]'h).getLsbD (j % 8) else false := by
  induction l with
  | nil =>
    intro j
    simp [BitVec.fromLEBytes]
  | cons b rest ih =>
    intro j
    simp only [BitVec.fromLEBytes, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, List.length_cons]
    by_cases hj8 : j < 8
    · have hdiv : j / 8 = 0 := Nat.div_eq_of_lt hj8
      have hmod : j % 8 = j := Nat.mod_eq_of_lt hj8
      have hlt : j < 8 * (rest.length + 1) := by omega
      simp [hj8, hdiv, hmod, hlt]
    · have hge : 8 ≤ j := by omega
      have hbf : b.getLsbD j = false := bv_getLsbD_false_of_ge b hge
      have hdiv : j / 8 = (j - 8) / 8 + 1 := by omega
      have hmod : j % 8 = (j - 8) % 8 := by omega
      by_cases hlt : j < 8 * (rest.length + 1)
      · have hlt' : j - 8 < 8 * (rest.length + 1) := by omega
        have hdivlt : (j - 8) / 8 < rest.length := by omega
        rw [hbf, Bool.and_false, Bool.false_or, decide_eq_true hlt, Bool.true_and,
          decide_eq_false hj8, Bool.not_false, Bool.true_and, decide_eq_true hlt', Bool.true_and,
          ih (j - 8)]
        simp only [hdivlt, ↓reduceDIte, hdiv, hmod, List.getElem_cons_succ]
        have hlt1 : (j - 8) / 8 + 1 < rest.length + 1 := by omega
        simp [hlt1]
      · have hdivge : ¬(j / 8 < rest.length + 1) := by omega
        simp [hj8, hge, hlt, hdivge]

private theorem fromBEBytes_getLsbD (l : List (BitVec 8)) (j : Nat) :
    (BitVec.fromBEBytes l).getLsbD j =
      if h : j / 8 < l.length then
        (l[l.length - 1 - j / 8]'(by omega)).getLsbD (j % 8)
      else false := by
  simp only [BitVec.fromBEBytes, BitVec.getLsbD_cast, fromLEBytes_getLsbD, List.length_reverse]
  split
  · rename_i h
    rw [List.getElem_reverse]
  · rfl

private theorem u64_shift8_getLsbD (x : UInt64) (b : UInt8) (j : Nat) (hj : j < 64) :
    ((x <<< 8) ||| b.toUInt64).toBitVec.getLsbD j =
      if j < 8 then b.toBitVec.getLsbD j else x.toBitVec.getLsbD (j - 8) := by
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases hj8 : j < 8
  · simp [hj8]
  · have hge : 8 ≤ j := by omega
    simp [hj8, hge, hj]
    exact (BitVec.getLsbD_eq_getElem (by omega : j - 8 < 64)).symm

private theorem foldl_unsignedBE_getLsbD (bs : List UInt8) :
    ∀ (acc : UInt64) (j : Nat), j < 64 →
      (bs.foldl (fun (n : UInt64) b => (n <<< 8) ||| b.toUInt64) acc).toBitVec.getLsbD j =
        if h : j / 8 < bs.length then
          (bs[bs.length - 1 - j / 8]'(by omega)).toBitVec.getLsbD (j % 8)
        else
          acc.toBitVec.getLsbD (j - 8 * bs.length) := by
  induction bs with
  | nil =>
    intro acc j hj
    simp
  | cons b rest ih =>
    intro acc j hj
    simp only [List.foldl_cons, List.length_cons]
    rw [ih ((acc <<< 8) ||| b.toUInt64) j hj]
    by_cases h1 : j / 8 < rest.length
    · have h2 : j / 8 < rest.length + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : rest.length - j / 8 = (rest.length - 1 - j / 8) + 1 := by omega
      simp [hidx]
    · by_cases h2 : j / 8 < rest.length + 1
      · have heq : j / 8 = rest.length := by omega
        have hsub64 : j - 8 * rest.length < 64 := by omega
        have hmod : j - 8 * rest.length = j % 8 := by omega
        have hidx : rest.length - j / 8 = 0 := by omega
        simp only [h1, h2, ↓reduceDIte]
        rw [u64_shift8_getLsbD acc b (j - 8 * rest.length) hsub64]
        have hmodlt : j % 8 < 8 := Nat.mod_lt _ (by omega)
        simp [hmod, hmodlt, hidx]
      · have hsub : ¬(j - 8 * rest.length < 8) := by omega
        have hsub64 : j - 8 * rest.length < 64 := by omega
        have hsubeq : j - 8 * rest.length - 8 = j - 8 * (rest.length + 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        rw [u64_shift8_getLsbD acc b (j - 8 * rest.length) hsub64]
        simp [hsub, hsubeq]

private theorem unsignedBE_getLsbD (bs : List UInt8) (j : Nat) (hj : j < 64) :
    (decodeValue.unsignedBE bs).toBitVec.getLsbD j =
      if h : j / 8 < bs.length then
        (bs[bs.length - 1 - j / 8]'(by omega)).toBitVec.getLsbD (j % 8)
      else false := by
  unfold decodeValue.unsignedBE
  rw [foldl_unsignedBE_getLsbD bs 0 j hj]
  split
  · rfl
  · simp

private theorem msb_test_iff (b : UInt8) :
    (b &&& 0x80 = 0) ↔ (b.toBitVec.getLsbD 7 = false) := by
  constructor
  · intro heq
    have h7 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 7) heq
    simpa [UInt8.toBitVec_and] using h7
  · intro h7
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, UInt8.toBitVec_zero, BitVec.getLsbD_zero]
    have h0x80 : ((0x80 : UInt8).toBitVec).getLsbD j = decide (j = 7) := by
      have : j < 8 := hj
      match j, this with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
    rw [h0x80]
    by_cases hj7 : j = 7
    · subst hj7
      simpa using h7
    · simp [hj7]

private theorem signExtendBE_getLsbD (bs : List UInt8) (hne : bs ≠ []) (hlen : bs.length ≤ 8)
    (j : Nat) (hj : j < 64) :
    (decodeValue.signExtendBE bs).toBitVec.getLsbD j =
      if h : j / 8 < bs.length then
        (bs[bs.length - 1 - j / 8]'(by omega)).toBitVec.getLsbD (j % 8)
      else
        (bs[0]'(List.length_pos_of_ne_nil hne)).toBitVec.getLsbD 7 := by
  have hpos : 0 < bs.length := List.length_pos_of_ne_nil hne
  have hhead : bs.headD 0 = bs[0]'hpos := by
    cases bs with
    | nil => contradiction
    | cons _ _ => rfl
  unfold decodeValue.signExtendBE
  rw [hhead]
  by_cases h8 : bs.length ≥ 8
  · have hlen8 : bs.length = 8 := by omega
    have hdiv : j / 8 < bs.length := by omega
    simp only [h8, true_or, ↓reduceIte, unsignedBE_getLsbD bs j hj, hdiv, ↓reduceDIte]
  · have hlt8 : bs.length < 8 := by omega
    simp only [h8, false_or]
    by_cases hmsb : (bs[0]'hpos).toBitVec.getLsbD 7 = false
    · have hcond : (bs[0]'hpos &&& 0x80 = 0) := (msb_test_iff _).2 hmsb
      simp only [hcond, ↓reduceIte, unsignedBE_getLsbD bs j hj, hmsb]
    · have hcond : ¬(bs[0]'hpos &&& 0x80 = 0) := fun h => hmsb ((msb_test_iff _).1 h)
      have htrue : (bs[0]'hpos).toBitVec.getLsbD 7 = true := by
        cases h : (bs[0]'hpos).toBitVec.getLsbD 7 <;> simp_all
      simp only [hcond, ↓reduceIte, htrue, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
        BitVec.getLsbD_or, unsignedBE_getLsbD bs j hj]
      have hsh_nat : ((UInt64.ofNat (8 * bs.length)).toBitVec % 64).toNat = 8 * bs.length := by
        simp [BitVec.toNat_umod, UInt64.toBitVec_ofNat, Nat.mod_eq_of_lt (by omega : 8 * bs.length < 64)]
      have hsh_eq : (UInt64.ofInt (-1)).toBitVec <<< ((UInt64.ofNat (8 * bs.length)).toBitVec % 64) =
          (UInt64.ofInt (-1)).toBitVec <<< (8 * bs.length) := by
        change (UInt64.ofInt (-1)).toBitVec <<< ((UInt64.ofNat (8 * bs.length)).toBitVec % 64).toNat = _
        rw [hsh_nat]
      rw [hsh_eq]
      by_cases hlt : j / 8 < bs.length
      · have hnotge : ¬(8 * bs.length ≤ j) := by omega
        simp [hlt, BitVec.getLsbD_shiftLeft, hnotge]
      · have hge : 8 * bs.length ≤ j := by omega
        have hlt64 : j - 8 * bs.length < 64 := by omega
        have hneg1 : (UInt64.ofInt (-1)).toBitVec.getLsbD (j - 8 * bs.length) = true := by
          have : (UInt64.ofInt (-1)).toBitVec = BitVec.allOnes 64 := by decide
          rw [this, BitVec.getLsbD_allOnes]
          simp [hlt64]
        have hnotlt : ¬(j < 8 * bs.length) := by omega
        rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, decide_eq_false hnotlt,
          Bool.not_false, Bool.true_and, Bool.true_and, hneg1, Bool.true_or]
        simp [hlt]

private theorem fromBEBytes_eq_unsignedBE (bs : List Std.U8) (hlen : bs.length = 8) :
    (BitVec.fromBEBytes (bs.map Std.U8.bv)).cast (by simp [hlen]) =
      (decodeValue.unsignedBE (u8List bs)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_cast, fromBEBytes_getLsbD, unsignedBE_getLsbD (u8List bs) j hj]
  have hdiv : j / 8 < 8 := by omega
  simp [u8List, u8ToUInt8, hlen, hdiv]

private theorem list_eq_1 {α : Type} {l : List α} (h : l.length = 1) :
    l = [l[0]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | _⟩ <;> simp at h; rfl

private theorem list_eq_2 {α : Type} {l : List α} (h : l.length = 2) :
    l = [l[0]'(by omega), l[1]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at h; rfl

private theorem list_eq_3 {α : Type} {l : List α} (h : l.length = 3) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at h; rfl

private theorem list_eq_4 {α : Type} {l : List α} (h : l.length = 4) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega), l[3]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at h; rfl

private theorem list_eq_6 {α : Type} {l : List α} (h : l.length = 6) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega),
         l[3]'(by omega), l[4]'(by omega), l[5]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h; rfl

private theorem list_eq_8 {α : Type} {l : List α} (h : l.length = 8) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega), l[3]'(by omega),
         l[4]'(by omega), l[5]'(by omega), l[6]'(by omega), l[7]'(by omega)] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h; rfl

/-- Exact specification for `read_be_u64` on an 8-byte slice. -/
theorem read_be_u64_spec (input : Slice Std.U8) (h : input.length = 8) :
    read_be_u64 input ⦃ v => u64ToUInt64 v = decodeValue.unsignedBE (u8List input.val) ⦄ := by
  unfold read_be_u64
  step*
  have hlist : input.val = [i, i1, i2, i3, i4, i5, i6, i7] := by
    rw [list_eq_8 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq
  exact fromBEBytes_eq_unsignedBE [i, i1, i2, i3, i4, i5, i6, i7] rfl

private theorem read_be_signed_1 (input : Slice Std.U8) (h : input.length = 1) :
    read_be_signed input 1#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← lift (UScalar.hcast .I8 i)
    ok (IScalar.cast .I64 i1)) ⦃ _ => _ ⦄
  step*
  have hlist : input.val = [i] := by rw [list_eq_1 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [signExtendBE_getLsbD _ (by simp [u8List]) (by simp [u8List]) j hj]
  have hi1 : i1.bv = i.bv := by rw [i1_post]; rfl
  change (BitVec.signExtend 64 i1.bv).getLsbD j = _
  rw [hi1, BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases hj8 : j < 8
  · have hdiv : j / 8 = 0 := Nat.div_eq_of_lt hj8
    have hmod : j % 8 = j := Nat.mod_eq_of_lt hj8
    simp [hj8, hdiv, hmod, u8List, u8ToUInt8]
  · have hdiv : ¬(j / 8 < 1) := by omega
    simp [hj8, hdiv, u8List, u8ToUInt8]

private theorem read_be_signed_2 (input : Slice Std.U8) (h : input.length = 2) :
    read_be_signed input 2#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← Slice.index_usize input 1#usize
    let i2 ← lift (core.num.I16.from_be_bytes (Array.make 2#usize [i, i1]))
    ok (IScalar.cast .I64 i2)) ⦃ _ => _ ⦄
  step*
  have hlist : input.val = [i, i1] := by rw [list_eq_2 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [signExtendBE_getLsbD _ (by simp [u8List]) (by simp [u8List]) j hj]
  change (BitVec.signExtend 64 i2.bv).getLsbD j = _
  rw [BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and, i2_post,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_cast, BitVec.getLsbD_cast,
    fromBEBytes_getLsbD, fromBEBytes_getLsbD]
  by_cases hj16 : j < 16
  · have hdiv : j / 8 < 2 := by omega
    simp only [hj16, ↓reduceIte, hdiv, ↓reduceDIte, u8List, u8ToUInt8, Array.make,
      List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    have hidx : 1 - j / 8 = 0 ∨ 1 - j / 8 = 1 := by omega
    rcases hidx with h0 | h0 <;> simp [h0] <;> omega
  · have hdiv : ¬(j / 8 < 2) := by omega
    simp [hj16, hdiv, u8List, u8ToUInt8]

private theorem read_be_signed_3 (input : Slice Std.U8) (h : input.length = 3) :
    read_be_signed input 3#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 <<< 16#i32
    let i3 ← Slice.index_usize input 1#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let i6 ← lift (i2 ||| i5)
    let i7 ← Slice.index_usize input 2#usize
    let i8 ← lift (UScalar.cast .U32 i7)
    let bits ← lift (i6 ||| i8)
    let i9 ← bits <<< 8#i32
    let i10 ← lift (UScalar.hcast .I32 i9)
    let i11 ← i10 >>> 8#i32
    ok (IScalar.cast .I64 i11)) ⦃ _ => _ ⦄
  step*
  have hlist : input.val = [i, i3, i7] := by rw [list_eq_3 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [signExtendBE_getLsbD _ (by simp [u8List]) (by simp [u8List]) j hj]
  have hbits : ∀ k < 32, bits.bv.getLsbD k =
      if k < 8 then i7.bv.getLsbD k
      else if k < 16 then i3.bv.getLsbD (k - 8)
      else if k < 24 then i.bv.getLsbD (k - 16)
      else false := by
    intro k hk
    have hbv : bits.bv = ((i.bv.setWidth 32 <<< 16) ||| (i3.bv.setWidth 32 <<< 8)) ||| i7.bv.setWidth 32 := by
      simp only [bits_post1, i6_post1, i2_post1, i5_post1, i1_post, i4_post, i8_post]; rfl
    rw [hbv]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk8 : k < 8
    · simp [hk8, show ¬(16 ≤ k) by omega]
    · by_cases hk16 : k < 16
      · simp [hk8, hk16, show 8 ≤ k by omega, show k - 8 < 32 by omega]
      · by_cases hk24 : k < 24
        · have hf3 : i3.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i3.bv (by omega)
          simp [hk8, hk16, hk24, hf3, show 8 ≤ k by omega,
            show k - 16 < 32 by omega, show k - 8 < 32 by omega]
        · have hf3 : i3.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i3.bv (by omega)
          have hf0 : i.bv.getLsbD (k - 16) = false := bv_getLsbD_false_of_ge i.bv (by omega)
          simp [hk8, hk16, hk24, hf3, hf0, show 8 ≤ k by omega,
            show k - 16 < 32 by omega, show k - 8 < 32 by omega]
  have hi11 : ∀ k < 32, i11.bv.getLsbD k =
      if k < 24 then bits.bv.getLsbD k else bits.bv.getLsbD 23 := by
    intro k hk
    have hbv : i11.bv = (bits.bv <<< 8).sshiftRight 8 := by
      simp only [i11_post1, i10_post, UScalar.hcast, i9_post1]; rfl
    rw [hbv, BitVec.getLsbD_sshiftRight]
    by_cases hk24 : k < 24
    · simp [hk, hk24, show 8 + k < 32 by omega, show ¬(32 ≤ k) by omega]
    · simp [hk24, BitVec.msb_eq_getLsbD_last, show ¬(8 + k < 32) by omega, show ¬(32 ≤ k) by omega]
  change (BitVec.signExtend 64 i11.bv).getLsbD j = _
  rw [BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases hj8 : j < 8
  · have hj32 : j < 32 := by omega
    have hdiv0 : j / 8 = 0 := Nat.div_eq_of_lt hj8
    have hmod0 : j % 8 = j := Nat.mod_eq_of_lt hj8
    simp only [hj32, ↓reduceIte, hi11 j hj32, show j < 24 by omega, hbits j hj32, hj8,
      u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      hdiv0, hmod0]
    rfl
  · by_cases hj16 : j < 16
    · have hj32 : j < 32 := by omega
      have hdiv1 : j / 8 = 1 := by omega
      have hmod1 : j % 8 = j - 8 := by omega
      simp only [hj32, ↓reduceIte, hi11 j hj32, show j < 24 by omega, hbits j hj32, hj8, hj16,
        u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        hdiv1, hmod1]
      rfl
    · by_cases hj24 : j < 24
      · have hj32 : j < 32 := by omega
        have hdiv2 : j / 8 = 2 := by omega
        have hmod2 : j % 8 = j - 16 := by omega
        simp only [hj32, ↓reduceIte, hi11 j hj32, hj24, hbits j hj32, hj8, hj16,
          u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          hdiv2, hmod2]
        rfl
      · have hdiv3 : ¬(j / 8 < 3) := by omega
        simp only [u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons,
          List.length_nil, hdiv3, ↓reduceDIte]
        by_cases hj32 : j < 32
        · simp only [hj32, ↓reduceIte, hi11 j hj32, hj24, hbits 23 (by omega)]; rfl
        · simp only [hj32, ↓reduceIte, hi11 31 (by omega), show ¬(31 < 24) by omega,
            hbits 23 (by omega)]; rfl

private theorem read_be_signed_4 (input : Slice Std.U8) (h : input.length = 4) :
    read_be_signed input 4#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← Slice.index_usize input 1#usize
    let i2 ← Slice.index_usize input 2#usize
    let i3 ← Slice.index_usize input 3#usize
    let i4 ← lift (core.num.I32.from_be_bytes (Array.make 4#usize [i, i1, i2, i3]))
    ok (IScalar.cast .I64 i4)) ⦃ _ => _ ⦄
  step*
  have hlist : input.val = [i, i1, i2, i3] := by rw [list_eq_4 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [signExtendBE_getLsbD _ (by simp [u8List]) (by simp [u8List]) j hj]
  change (BitVec.signExtend 64 i4.bv).getLsbD j = _
  rw [BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and, i4_post,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_cast, BitVec.getLsbD_cast,
    fromBEBytes_getLsbD, fromBEBytes_getLsbD]
  by_cases hj32 : j < 32
  · have hdiv : j / 8 < 4 := by omega
    simp only [hj32, ↓reduceIte, hdiv, ↓reduceDIte, u8List, u8ToUInt8, Array.make,
      List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    have hidx : 3 - j / 8 = 0 ∨ 3 - j / 8 = 1 ∨ 3 - j / 8 = 2 ∨ 3 - j / 8 = 3 := by omega
    rcases hidx with h0 | h0 | h0 | h0 <;> simp [h0] <;> omega
  · have hdiv : ¬(j / 8 < 4) := by omega
    simp [hj32, hdiv, u8List, u8ToUInt8]

private theorem read_be_signed_5 (input : Slice Std.U8) (h : input.length = 6) :
    read_be_signed input 5#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< 40#i32
    let i3 ← Slice.index_usize input 1#usize
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i4 <<< 32#i32
    let i6 ← lift (i2 ||| i5)
    let i7 ← Slice.index_usize input 2#usize
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← i8 <<< 24#i32
    let i10 ← lift (i6 ||| i9)
    let i11 ← Slice.index_usize input 3#usize
    let i12 ← lift (UScalar.cast .U64 i11)
    let i13 ← i12 <<< 16#i32
    let i14 ← lift (i10 ||| i13)
    let i15 ← Slice.index_usize input 4#usize
    let i16 ← lift (UScalar.cast .U64 i15)
    let i17 ← i16 <<< 8#i32
    let i18 ← lift (i14 ||| i17)
    let i19 ← Slice.index_usize input 5#usize
    let i20 ← lift (UScalar.cast .U64 i19)
    let bits ← lift (i18 ||| i20)
    let i21 ← bits <<< 16#i32
    let i22 ← lift (UScalar.hcast .I64 i21)
    i22 >>> 16#i32) ⦃ _ => _ ⦄
  step*
  rename_i i23 _ i23_post1
  have hlist : input.val = [i, i3, i7, i11, i15, i19] := by rw [list_eq_6 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [signExtendBE_getLsbD _ (by simp [u8List]) (by simp [u8List]) j hj]
  have hbits : ∀ k < 64, bits.bv.getLsbD k =
      if k < 8 then i19.bv.getLsbD k
      else if k < 16 then i15.bv.getLsbD (k - 8)
      else if k < 24 then i11.bv.getLsbD (k - 16)
      else if k < 32 then i7.bv.getLsbD (k - 24)
      else if k < 40 then i3.bv.getLsbD (k - 32)
      else if k < 48 then i.bv.getLsbD (k - 40)
      else false := by
    intro k hk
    have hbv : bits.bv =
        (((((i.bv.setWidth 64 <<< 40) ||| (i3.bv.setWidth 64 <<< 32)) ||| (i7.bv.setWidth 64 <<< 24)) |||
          (i11.bv.setWidth 64 <<< 16)) ||| (i15.bv.setWidth 64 <<< 8)) ||| i19.bv.setWidth 64 := by
      simp only [bits_post1, i18_post1, i14_post1, i10_post1, i6_post1,
        i2_post1, i5_post1, i9_post1, i13_post1, i17_post1,
        i1_post, i4_post, i8_post, i12_post, i16_post, i20_post]; rfl
    rw [hbv]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases hk8 : k < 8
    · simp [hk8, show ¬(40 ≤ k) by omega, show ¬(32 ≤ k) by omega,
        show ¬(24 ≤ k) by omega, show ¬(16 ≤ k) by omega]
    · by_cases hk16 : k < 16
      · simp [hk8, hk16, show ¬(40 ≤ k) by omega, show ¬(32 ≤ k) by omega,
          show ¬(24 ≤ k) by omega, show 8 ≤ k by omega, show k - 8 < 64 by omega]
      · by_cases hk24 : k < 24
        · have hf15 : i15.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i15.bv (by omega)
          simp [hk8, hk16, hk24, hf15, show ¬(40 ≤ k) by omega, show ¬(32 ≤ k) by omega,
            show 8 ≤ k by omega, show k - 16 < 64 by omega, show k - 8 < 64 by omega]
        · by_cases hk32 : k < 32
          · have hf15 : i15.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i15.bv (by omega)
            have hf11 : i11.bv.getLsbD (k - 16) = false := bv_getLsbD_false_of_ge i11.bv (by omega)
            simp [hk8, hk16, hk24, hk32, hf15, hf11, show ¬(40 ≤ k) by omega,
              show 8 ≤ k by omega, show k - 24 < 64 by omega, show k - 16 < 64 by omega,
              show k - 8 < 64 by omega]
          · by_cases hk40 : k < 40
            · have hf15 : i15.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i15.bv (by omega)
              have hf11 : i11.bv.getLsbD (k - 16) = false := bv_getLsbD_false_of_ge i11.bv (by omega)
              have hf7 : i7.bv.getLsbD (k - 24) = false := bv_getLsbD_false_of_ge i7.bv (by omega)
              simp [hk8, hk16, hk24, hk32, hk40, hf15, hf11, hf7,
                show 8 ≤ k by omega, show k - 32 < 64 by omega, show k - 24 < 64 by omega,
                show k - 16 < 64 by omega, show k - 8 < 64 by omega]
            · by_cases hk48 : k < 48
              · have hf15 : i15.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i15.bv (by omega)
                have hf11 : i11.bv.getLsbD (k - 16) = false := bv_getLsbD_false_of_ge i11.bv (by omega)
                have hf7 : i7.bv.getLsbD (k - 24) = false := bv_getLsbD_false_of_ge i7.bv (by omega)
                have hf3 : i3.bv.getLsbD (k - 32) = false := bv_getLsbD_false_of_ge i3.bv (by omega)
                simp [hk8, hk16, hk24, hk32, hk40, hk48, hf15, hf11, hf7, hf3,
                  show 8 ≤ k by omega, show k - 40 < 64 by omega, show k - 32 < 64 by omega,
                  show k - 24 < 64 by omega, show k - 16 < 64 by omega, show k - 8 < 64 by omega]
              · have hf15 : i15.bv.getLsbD (k - 8) = false := bv_getLsbD_false_of_ge i15.bv (by omega)
                have hf11 : i11.bv.getLsbD (k - 16) = false := bv_getLsbD_false_of_ge i11.bv (by omega)
                have hf7 : i7.bv.getLsbD (k - 24) = false := bv_getLsbD_false_of_ge i7.bv (by omega)
                have hf3 : i3.bv.getLsbD (k - 32) = false := bv_getLsbD_false_of_ge i3.bv (by omega)
                have hf0 : i.bv.getLsbD (k - 40) = false := bv_getLsbD_false_of_ge i.bv (by omega)
                simp [hk8, hk16, hk24, hk32, hk40, hk48, hf15, hf11, hf7, hf3, hf0,
                  show 8 ≤ k by omega, show k - 40 < 64 by omega, show k - 32 < 64 by omega,
                  show k - 24 < 64 by omega, show k - 16 < 64 by omega, show k - 8 < 64 by omega]
  have hbv23 : i23.bv = (bits.bv <<< 16).sshiftRight 16 := by
    simp only [i23_post1, i22_post, UScalar.hcast, i21_post1]; rfl
  change i23.bv.getLsbD j = _
  rw [hbv23, BitVec.getLsbD_sshiftRight]
  by_cases hj48 : j < 48
  · have hdiv6 : j / 8 < 6 := by omega
    have hlt64 : 16 + j < 64 := by omega
    have hnotge : ¬(64 ≤ j) := by omega
    simp only [hnotge, decide_false, Bool.not_false, Bool.true_and, hlt64, ↓reduceIte,
      BitVec.getLsbD_shiftLeft, decide_true, show ¬(16 + j < 16) by omega,
      Nat.add_sub_cancel_left, hbits j hj,
      u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      hdiv6, ↓reduceDIte]
    by_cases hj8 : j < 8
    · have h0 : j / 8 = 0 := by omega
      have hm : j % 8 = j := by omega
      simp [hj8, h0, hm]
    · by_cases hj16 : j < 16
      · have h0 : j / 8 = 1 := by omega
        have hm : j % 8 = j - 8 := by omega
        simp [hj8, hj16, h0, hm]
      · by_cases hj24 : j < 24
        · have h0 : j / 8 = 2 := by omega
          have hm : j % 8 = j - 16 := by omega
          simp [hj8, hj16, hj24, h0, hm]
        · by_cases hj32 : j < 32
          · have h0 : j / 8 = 3 := by omega
            have hm : j % 8 = j - 24 := by omega
            simp [hj8, hj16, hj24, hj32, h0, hm]
          · by_cases hj40 : j < 40
            · have h0 : j / 8 = 4 := by omega
              have hm : j % 8 = j - 32 := by omega
              simp [hj8, hj16, hj24, hj32, hj40, h0, hm]
            · have h0 : j / 8 = 5 := by omega
              have hm : j % 8 = j - 40 := by omega
              simp [hj8, hj16, hj24, hj32, hj40, hj48, h0, hm]
  · have hdiv6 : ¬(j / 8 < 6) := by omega
    have hlt64 : ¬(16 + j < 64) := by omega
    have hnotge : ¬(64 ≤ j) := by omega
    simp only [hnotge, decide_false, Bool.not_false, Bool.true_and, hlt64, ↓reduceIte,
      BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
      u8List, u8ToUInt8, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      hdiv6, ↓reduceDIte]
    have h47 := hbits 47 (by omega)
    simpa [BitVec.getLsbD_eq_getElem] using h47

private theorem read_be_signed_6 (input : Slice Std.U8) (h : input.length = 8) :
    read_be_signed input 6#u64 ⦃ v => i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  change (do
    let i ← Slice.index_usize input 0#usize
    let i1 ← Slice.index_usize input 1#usize
    let i2 ← Slice.index_usize input 2#usize
    let i3 ← Slice.index_usize input 3#usize
    let i4 ← Slice.index_usize input 4#usize
    let i5 ← Slice.index_usize input 5#usize
    let i6 ← Slice.index_usize input 6#usize
    let i7 ← Slice.index_usize input 7#usize
    ok (core.num.I64.from_be_bytes (Array.make 8#usize [i, i1, i2, i3, i4, i5, i6, i7]))) ⦃ _ => _ ⦄
  step*
  have hlist : input.val = [i, i1, i2, i3, i4, i5, i6, i7] := by rw [list_eq_8 h]; simp_all
  rw [hlist]
  apply UInt64.eq_of_toBitVec_eq
  have hse : decodeValue.signExtendBE (u8List [i, i1, i2, i3, i4, i5, i6, i7]) =
      decodeValue.unsignedBE (u8List [i, i1, i2, i3, i4, i5, i6, i7]) := by
    simp [decodeValue.signExtendBE, u8List]
  rw [hse]
  exact fromBEBytes_eq_unsignedBE [i, i1, i2, i3, i4, i5, i6, i7] rfl

/-- Exact specification for `read_be_signed` for all SQLite integer serial types `1..=6`. -/
theorem read_be_signed_spec (input : Slice Std.U8) (st : Std.U64)
    (hst : 1 ≤ st.val ∧ st.val ≤ 6)
    (h : input.length = (serialContentSize st.val).getD 0) :
    read_be_signed input st ⦃ v =>
      i64ToUInt64 v = decodeValue.signExtendBE (u8List input.val) ⦄ := by
  have h1 : st.val = 1 ∨ st.val = 2 ∨ st.val = 3 ∨ st.val = 4 ∨ st.val = 5 ∨ st.val = 6 := by omega
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
  · have : st = 1#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_1 input (by simpa [serialContentSize] using h)
  · have : st = 2#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_2 input (by simpa [serialContentSize] using h)
  · have : st = 3#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_3 input (by simpa [serialContentSize] using h)
  · have : st = 4#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_4 input (by simpa [serialContentSize] using h)
  · have : st = 5#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_5 input (by simpa [serialContentSize] using h)
  · have : st = 6#u64 := UScalar.eq_of_val_eq h1; subst this
    exact read_be_signed_6 input (by simpa [serialContentSize] using h)

/-! ### Section 4: Total panic-free decoding & exact refinement against `Specs.Record` -/

theorem list_slice_eq_take_drop {α : Type} (l : List α) (a b : Nat) :
    List.slice a b l = (l.drop a).take (b - a) := by
  simp [List.slice, List.take_drop]

private theorem u8List_slice (l : List Std.U8) (a b : Nat) :
    u8List (List.slice a b l) = ((u8List l).drop a).take (b - a) := by
  rw [list_slice_eq_take_drop l a b]
  simp [u8List, List.map_take, List.map_drop]

private theorem u8List_slice_alt (l : List Std.U8) (a b : Nat) :
    u8List (List.slice a b l) = ((u8List l).take b).drop a := by
  rw [list_slice_eq_take_drop l a b, List.drop_take]
  simp [u8List, List.map_take, List.map_drop]

/-- Exact specification & bounds safety for `decode_value`:
    always terminates without panicking and refines `Specs.Record.decodeValue`. -/
theorem decode_value_spec (st : Std.U64) (input : Slice Std.U8) (offset : Std.Usize)
    (hoff : offset.val ≤ input.length) :
    decode_value st input offset ⦃ r =>
      match decodeValue st.val ((u8List input.val).drop offset.val) with
      | none => ∃ e, r = core.result.Result.Err e
      | some (v, rest) =>
          ∃ size, serialContentSize st.val = some size ∧
            ∃ rv next, r = core.result.Result.Ok (rv, next) ∧
              toSpecValue rv = v ∧
              next.val = offset.val + size ∧
              next.val ≤ input.length ∧
              (u8List input.val).drop next.val = rest ⦄ := by
  unfold decode_value
  have hs := serial_type_content_size_spec st
  step with hs
  cases hsize : serialContentSize st.val with
  | none =>
    simp only [hsize] at r_post
    rw [r_post]
    simp only [WP.spec_ok, decodeValue, hsize]
    exact ⟨Error.Corrupt, rfl⟩
  | some n =>
    simp only [hsize] at r_post
    by_cases hnmax : n ≤ Std.Usize.max
    · simp only [hnmax, ↓reduceIte] at r_post
      rcases r_post with ⟨size, rfl, hsize_val⟩
      dsimp only
      have hnotgt : ¬(offset > input.len) := by scalar_tac
      simp only [hnotgt, ↓reduceIte]
      step -- i2 ← input.len - offset
      by_cases hgt_size : size > i2
      · simp only [hgt_size, ↓reduceIte, WP.spec_ok]
        have hgt : n > ((u8List input.val).drop offset.val).length := by
          simp only [List.length_drop, u8List, List.length_map]
          scalar_tac
        simp only [decodeValue, hsize, hgt, ↓reduceIte]
        exact ⟨Error.UnexpectedEof, rfl⟩
      · simp only [hgt_size, ↓reduceIte]
        step -- end ← offset + size
        step -- content ← Slice.index ...
        have hle : ¬(n > ((u8List input.val).drop offset.val).length) := by
          simp only [List.length_drop, u8List, List.length_map]
          scalar_tac
        have hcontent_eq : u8List content.val = ((u8List input.val).drop offset.val).take n := by
          rw [content_post, u8List_slice input.val offset.val «end».val]
          have hsub : «end».val - offset.val = n := by scalar_tac
          rw [hsub]
        have hrest_eq : (u8List input.val).drop «end».val =
            ((u8List input.val).drop offset.val).drop n := by
          rw [List.drop_drop]
          have : offset.val + n = «end».val := by scalar_tac
          rw [this]
        have hst_cases : st = 0#u64 ∨ st = 7#u64 ∨ st = 8#u64 ∨ st = 9#u64 ∨
            (1 ≤ st.val ∧ st.val ≤ 6) ∨ 12 ≤ st.val := by
          have hne1011 : st.val ≠ 10 ∧ st.val ≠ 11 :=
            ⟨fun h10 => by simp [serialContentSize, h10] at hsize,
             fun h11 => by simp [serialContentSize, h11] at hsize⟩
          by_cases h0 : st.val = 0
          · exact Or.inl (UScalar.eq_of_val_eq h0)
          · by_cases h7 : st.val = 7
            · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h7))
            · by_cases h8 : st.val = 8
              · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h8)))
              · by_cases h9 : st.val = 9
                · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h9))))
                · by_cases h6 : st.val ≤ 6
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h6⟩))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
        rcases hst_cases with rfl | rfl | rfl | rfl | h16 | h12
        · -- st = 0 (Null)
          simp only [decodeValue, hsize, hle, ↓reduceIte]
          change ok (core.result.Result.Ok (RecordValue.Null, «end»)) ⦃ _ => _ ⦄
          simp only [WP.spec_ok]
          exact ⟨n, rfl, RecordValue.Null, «end», rfl, rfl, by scalar_tac, by scalar_tac, hrest_eq⟩
        · -- st = 7 (Real)
          have hclen : content.length = 8 := by
            simp [serialContentSize] at hsize
            scalar_tac
          change (do
            let i3 ← read_be_u64 content
            ok (core.result.Result.Ok (RecordValue.Real i3, «end»))) ⦃ _ => _ ⦄
          have hr := read_be_u64_spec content hclen
          step with hr
          have hn8 : n = 8 := by simpa [serialContentSize] using hsize.symm
          subst hn8
          have h7 : serialContentSize 7 = some 8 := rfl
          simp only [decodeValue, show (7#u64).val = 7 by rfl, h7, hle, ↓reduceIte]
          refine ⟨8, rfl, RecordValue.Real i3, «end», rfl, ?_, by scalar_tac, by scalar_tac, hrest_eq⟩
          simp [toSpecValue, i3_post, hcontent_eq]
        · -- st = 8 (Integer 0)
          have hn0 : n = 0 := by simpa [serialContentSize] using hsize.symm
          subst hn0
          change ok (core.result.Result.Ok (RecordValue.Integer 0#i64, «end»)) ⦃ _ => _ ⦄
          have h8 : serialContentSize 8 = some 0 := rfl
          simp only [WP.spec_ok, decodeValue, show (8#u64).val = 8 by rfl, h8, hle, ↓reduceIte]
          refine ⟨0, rfl, RecordValue.Integer 0#i64, «end», rfl, rfl, by scalar_tac, by scalar_tac, hrest_eq⟩
        · -- st = 9 (Integer 1)
          have hn0 : n = 0 := by simpa [serialContentSize] using hsize.symm
          subst hn0
          change ok (core.result.Result.Ok (RecordValue.Integer 1#i64, «end»)) ⦃ _ => _ ⦄
          have h9 : serialContentSize 9 = some 0 := rfl
          simp only [WP.spec_ok, decodeValue, show (9#u64).val = 9 by rfl, h9, hle, ↓reduceIte]
          refine ⟨0, rfl, RecordValue.Integer 1#i64, «end», rfl, rfl, by scalar_tac, by scalar_tac, hrest_eq⟩
        · -- 1 ≤ st ≤ 6 (Signed integer)
          have hne0 : st ≠ 0#u64 := fun h => by subst h; simp at h16
          have hne7 : st ≠ 7#u64 := fun h => by subst h; simp at h16
          have hne8 : st ≠ 8#u64 := fun h => by subst h; simp at h16
          have hne9 : st ≠ 9#u64 := fun h => by subst h; simp at h16
          have hclen : content.length = (serialContentSize st.val).getD 0 := by
            rw [hsize]; simp; scalar_tac
          have h1le : 1#u64 ≤ st := by scalar_tac
          have hle6 : st ≤ 6#u64 := by scalar_tac
          split <;> try contradiction
          simp only [h1le, hle6, ↓reduceIte]
          have hr := read_be_signed_spec content st h16 hclen
          step with hr
          simp only [decodeValue, hsize, hle, ↓reduceIte, show ¬(st.val = 0) by omega, h16, and_self]
          refine ⟨n, rfl, RecordValue.Integer i3, «end», rfl, ?_, by scalar_tac, by scalar_tac, hrest_eq⟩
          simp [toSpecValue, i3_post, hcontent_eq]
        · -- st ≥ 12 (Blob or Text)
          have hne0 : st ≠ 0#u64 := fun h => by subst h; simp at h12
          have hne7 : st ≠ 7#u64 := fun h => by subst h; simp at h12
          have hne8 : st ≠ 8#u64 := fun h => by subst h; simp at h12
          have hne9 : st ≠ 9#u64 := fun h => by subst h; simp at h12
          have h1le : 1#u64 ≤ st := by scalar_tac
          have hnotle6 : ¬(st ≤ 6#u64) := by scalar_tac
          split <;> try contradiction
          simp only [h1le, hnotle6, ↓reduceIte]
          step*
          · -- even -> Blob
            have hmod : st.val % 2 = 0 := by
              have h1 : (st &&& 1#u64).val = st.val % 2 := by
                change (st.bv &&& 1#64).toNat = st.bv.toNat % 2
                have h : (1#64 : BitVec 64) = BitVec.ofNat 64 (2^1 - 1) := rfl
                rw [h, BitVec.toNat_and]
                exact Nat.and_two_pow_sub_one_eq_mod st.bv.toNat 1
              have h2 : i3.val = 0 := by simp [*]
              omega
            simp only [decodeValue, hsize, hle, ↓reduceIte, show ¬(st.val = 0) by omega,
              show ¬(1 ≤ st.val ∧ st.val ≤ 6) by omega, show ¬(st.val = 7) by omega,
              show ¬(st.val = 8) by omega, show ¬(st.val = 9) by omega, hmod]
            refine ⟨n, rfl, RecordValue.Blob v, «end», rfl, ?_, by scalar_tac, by scalar_tac, hrest_eq⟩
            simp only [toSpecValue, Value.blob.injEq]
            rw [← hcontent_eq, content_post]; rfl
          · -- odd -> Text
            have hmod : ¬(st.val % 2 = 0) := by
              have h1 : (st &&& 1#u64).val = st.val % 2 := by
                change (st.bv &&& 1#64).toNat = st.bv.toNat % 2
                have h : (1#64 : BitVec 64) = BitVec.ofNat 64 (2^1 - 1) := rfl
                rw [h, BitVec.toNat_and]
                exact Nat.and_two_pow_sub_one_eq_mod st.bv.toNat 1
              have h2 : i3.val ≠ 0 := fun h0 => by
                have : i3 = 0#u64 := UScalar.eq_of_val_eq h0
                contradiction
              omega
            simp only [decodeValue, hsize, hle, ↓reduceIte, show ¬(st.val = 0) by omega,
              show ¬(1 ≤ st.val ∧ st.val ≤ 6) by omega, show ¬(st.val = 7) by omega,
              show ¬(st.val = 8) by omega, show ¬(st.val = 9) by omega, hmod]
            refine ⟨n, rfl, RecordValue.Text v, «end», rfl, ?_, by scalar_tac, by scalar_tac, hrest_eq⟩
            simp only [toSpecValue, Value.text.injEq]
            rw [← hcontent_eq, content_post]; rfl
    · -- n > Usize.max: since input.length ≤ Usize.max, decodeValue also returns none!
      simp only [hnmax, ↓reduceIte] at r_post
      rw [r_post]
      have hgt : n > ((u8List input.val).drop offset.val).length := by
        simp only [List.length_drop, u8List, List.length_map]
        have := input.property
        omega
      simp only [WP.spec_ok, decodeValue, hsize, hgt, ↓reduceIte]
      exact ⟨Error.Corrupt, rfl⟩

private theorem specDecodeVarintAux_bounds :
    ∀ (idx : Nat) (acc : UInt64) (bs : List UInt8) (v : UInt64) (n : Nat),
      idx ≤ 8 →
      specDecodeVarintAux idx acc bs = some (v, n) →
      idx + 1 ≤ n ∧ n ≤ idx + bs.length := by
  intro idx acc bs v n hidx h
  match idx, bs with
  | _, [] => simp [specDecodeVarintAux] at h
  | 8, b :: rest =>
    simp [specDecodeVarintAux] at h
    rcases h with ⟨_, rfl⟩
    simp; omega
  | idx, b :: rest =>
    by_cases h8 : idx = 8
    · subst h8; simp [specDecodeVarintAux] at h; rcases h with ⟨_, rfl⟩; simp; omega
    · have hlt8 : idx < 8 := by omega
      have hunf : specDecodeVarintAux idx acc (b :: rest) =
          let acc' := (acc <<< 7) ||| (b &&& 0x7f).toUInt64
          if b < 0x80 then some (acc', idx + 1)
          else specDecodeVarintAux (idx + 1) acc' rest := by
        match idx, hlt8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hunf] at h
      dsimp only at h
      by_cases hb : b < 0x80
      · simp [hb] at h; rcases h with ⟨_, rfl⟩; simp
      · simp [hb] at h
        have ih := specDecodeVarintAux_bounds (idx + 1) _ rest v n (by omega) h
        simp; omega
  termination_by _ _ bs _ _ => bs.length

private theorem specDecodeVarint_bounds {bs : List UInt8} {v : UInt64} {n : Nat}
    (h : specDecodeVarint bs = some (v, n)) : 1 ≤ n ∧ n ≤ bs.length := by
  have := specDecodeVarintAux_bounds 0 0 bs v n (by omega) h
  omega

/-- `decode_values` terminates on all bounded offsets and refines `Specs.Record.decodeValues`. -/
theorem decode_values_spec (input : Slice Std.U8) :
    ∀ (remaining : Nat) (header_offset header_end payload_offset : Std.Usize)
      (values : alloc.vec.Vec RecordValue),
      header_offset.val ≤ header_end.val →
      header_end.val ≤ input.length →
      payload_offset.val ≤ input.length →
      remaining = header_end.val - header_offset.val →
      values.length + remaining < Std.Usize.max →
      decode_values input header_offset header_end payload_offset values ⦃ r =>
        match decodeValues (((u8List input.val).take header_end.val).drop header_offset.val)
            ((u8List input.val).drop payload_offset.val) (toSpecValues values.val).reverse with
        | none => ∃ e, r = core.result.Result.Err e
        | some (vs, rest) =>
            if rest.isEmpty then
              ∃ out, r = core.result.Result.Ok out ∧ toSpecValues out.val = vs
            else
              ∃ e, r = core.result.Result.Err e ⦄ := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | ind remaining ih =>
    intro header_offset header_end payload_offset values hoff hend hpayload hmeasure hcap
    rw [decode_values.eq_def]
    by_cases heq : header_offset = header_end
    · simp only [heq, ↓reduceIte]
      have hnil : ((u8List input.val).take header_end.val).drop header_end.val = [] := by
        simp
      rw [hnil]
      simp only [decodeValues, List.reverse_reverse]
      by_cases hpend : payload_offset = input.len
      · simp only [hpend, ↓reduceIte, WP.spec_ok]
        have hempty : ((u8List input.val).drop input.len.val).isEmpty = true := by
          simp [u8List, Slice.len]
        rw [hempty]; simp
      · simp only [hpend, ↓reduceIte, WP.spec_ok]
        have hne : ((u8List input.val).drop payload_offset.val).isEmpty = false := by
          have hlt : payload_offset.val < input.length := by
            have : payload_offset.val ≠ input.length := fun h => hpend (UScalar.eq_of_val_eq h)
            omega
          simp [List.drop_eq_nil_iff, u8List]
          have : input.val.length = input.length := rfl
          omega
        rw [hne]; simp
    · simp only [heq, ↓reduceIte]
      have hlt : header_offset.val < header_end.val := by
        have : header_offset.val ≠ header_end.val := fun h => heq (UScalar.eq_of_val_eq h)
        omega
      let hdr := ((u8List input.val).take header_end.val).drop header_offset.val
      have hhdr_len : hdr.length = header_end.val - header_offset.val := by
        have hin : input.val.length = input.length := rfl
        simp [hdr, u8List, List.length_drop, List.length_take]
        omega
      have hhdr_ne : hdr ≠ [] := by
        intro hnil; rw [hnil] at hhdr_len; simp at hhdr_len; omega
      step -- s ← Slice.index ...
      have hs_eq : s.val.map u8ToUInt8 = hdr := by
        change u8List s.val = hdr
        rw [s_post, u8List_slice_alt input.val header_offset.val header_end.val]
      have hv := VSqlite.Proofs.Varint.decode_varint_refines_spec s
      step with hv
      cases hspec_v : specDecodeVarint hdr with
      | none =>
        rw [hs_eq, hspec_v] at r_post
        rw [r_post]
        simp only [WP.spec_ok]
        have hdv : decodeValues hdr ((u8List input.val).drop payload_offset.val)
            (toSpecValues values.val).reverse = none := by
          cases hhd : hdr with
          | nil => exact absurd hhd hhdr_ne
          | cons b bs =>
            rw [decodeValues.eq_def]
            simp only [← hhd, hspec_v]
        change (match decodeValues hdr ((u8List input.val).drop payload_offset.val)
            (toSpecValues values.val).reverse with
          | none => ∃ e, core.result.Result.Err Error.UnexpectedEof = core.result.Result.Err e
          | some (vs, rest) =>
              if rest.isEmpty then
                ∃ (out : alloc.vec.Vec RecordValue),
                  core.result.Result.Err Error.UnexpectedEof = core.result.Result.Ok out ∧ toSpecValues out.val = vs
              else
                ∃ e, core.result.Result.Err Error.UnexpectedEof = core.result.Result.Err e)
        rw [hdv]
        exact ⟨Error.UnexpectedEof, rfl⟩
      | some p =>
        rcases p with ⟨st_spec, used⟩
        rw [hs_eq, hspec_v] at r_post
        rcases r_post with ⟨st, st_len, hr_eq, hst_eq, hlen_eq⟩
        rw [hr_eq]; dsimp only
        have hbounds : 1 ≤ used ∧ used ≤ hdr.length := specDecodeVarint_bounds hspec_v
        step as ⟨ diff, hdiff, _ ⟩ -- diff ← header_end - header_offset
        have hnotgt : ¬(st_len > diff) := by scalar_tac
        simp only [hnotgt, ↓reduceIte]
        step -- next_header ← header_offset + st_len
        have hd := decode_value_spec st input payload_offset hpayload
        step with hd
        have hst_val : st.val = st_spec.toNat := by rw [← hst_eq]; rfl
        have hdv_unfold :
            decodeValues hdr ((u8List input.val).drop payload_offset.val)
              (toSpecValues values.val).reverse =
            match decodeValue st_spec.toNat ((u8List input.val).drop payload_offset.val) with
            | none => none
            | some (v, rest) =>
                decodeValues (hdr.drop used) rest (v :: (toSpecValues values.val).reverse) := by
          cases hhd : hdr with
          | nil => exact absurd hhd hhdr_ne
          | cons b bs =>
            rw [decodeValues.eq_def]
            simp only [← hhd, hspec_v, show ¬(used = 0 ∨ used > hdr.length) by omega, ↓reduceIte]
            rfl
        cases hspec_dv : decodeValue st_spec.toNat ((u8List input.val).drop payload_offset.val) with
        | none =>
          rw [hst_val, hspec_dv] at r1_post
          rcases r1_post with ⟨e, rfl⟩
          simp only [WP.spec_ok]
          change (match decodeValues hdr ((u8List input.val).drop payload_offset.val)
              (toSpecValues values.val).reverse with
            | none => ∃ e', core.result.Result.Err e = core.result.Result.Err e'
            | some (vs, rest) =>
                if rest.isEmpty then
                  ∃ (out : alloc.vec.Vec RecordValue),
                    core.result.Result.Err e = core.result.Result.Ok out ∧ toSpecValues out.val = vs
                else
                  ∃ e', core.result.Result.Err e = core.result.Result.Err e')
          rw [hdv_unfold, hspec_dv]
          exact ⟨e, rfl⟩
        | some p1 =>
          rcases p1 with ⟨v_spec, rest_spec⟩
          rw [hst_val, hspec_dv] at r1_post
          rcases r1_post with ⟨size, _, rv, next_payload, rfl, hrv_eq, hnext_eq, hnext_le, hrest_eq⟩
          dsimp only
          have hpush_lt : values.length < Std.Usize.max := by omega
          step as ⟨ values1, values1_post ⟩ -- values1 ← Vec.push values rv
          have hrem_lt : header_end.val - next_header.val < remaining := by scalar_tac
          have hnext_le_hend : next_header.val ≤ header_end.val := by scalar_tac
          have hcap1 : values1.length + (header_end.val - next_header.val) < Std.Usize.max := by
            scalar_tac
          have hrec := ih (header_end.val - next_header.val) hrem_lt
            next_header header_end next_payload values1
            hnext_le_hend hend hnext_le rfl hcap1
          have hhdr_drop : ((u8List input.val).take header_end.val).drop next_header.val =
              hdr.drop used := by
            simp only [hdr, List.drop_drop]
            have : header_offset.val + used = next_header.val := by scalar_tac
            rw [this]
          have hvals_rev : (toSpecValues values1.val).reverse =
              v_spec :: (toSpecValues values.val).reverse := by
            simp [values1_post, toSpecValues, hrv_eq]
          change decode_values input next_header header_end next_payload values1 ⦃ r =>
            match decodeValues hdr ((u8List input.val).drop payload_offset.val)
                (toSpecValues values.val).reverse with
            | none => ∃ e, r = core.result.Result.Err e
            | some (vs, rest) =>
                if rest.isEmpty then
                  ∃ out, r = core.result.Result.Ok out ∧ toSpecValues out.val = vs
                else
                  ∃ e, r = core.result.Result.Err e ⦄
          rw [hdv_unfold, hspec_dv]
          dsimp only
          rw [← hhdr_drop, ← hrest_eq, ← hvals_rev]
          exact hrec

private theorem u64_and_127_toNat (x : UInt64) : (x &&& 0x7f).toNat = x.toNat % 128 := by
  change (x.toBitVec &&& BitVec.ofNat 64 (2^7 - 1)).toNat = x.toBitVec.toNat % 128
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toBitVec.toNat 7

private theorem u64_and_255_toNat (x : UInt64) : (x &&& 0xff).toNat = x.toNat % 256 := by
  change (x.toBitVec &&& BitVec.ofNat 64 (2^8 - 1)).toNat = x.toBitVec.toNat % 256
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toBitVec.toNat 8

private theorem u8_and_127_toNat (b : UInt8) : (b &&& 0x7f).toNat = b.toNat % 128 := by
  change (b.toBitVec &&& BitVec.ofNat 8 (2^7 - 1)).toNat = b.toBitVec.toNat % 128
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toBitVec.toNat 7

private theorem u64_shl7_or_toNat (acc : UInt64) (b : UInt8) (hacc : acc.toNat < 2^57) :
    ((acc <<< 7) ||| (b &&& 0x7f).toUInt64).toNat = acc.toNat * 128 + b.toNat % 128 := by
  have hd : (b &&& 0x7f).toUInt64.toNat = b.toNat % 128 := by
    rw [UInt8.toNat_toUInt64, u8_and_127_toNat]
  have hd_lt : (b &&& 0x7f).toUInt64.toNat < 128 := by omega
  have hdisj : (acc.toBitVec <<< 7) &&& (b &&& 0x7f).toUInt64.toBitVec = 0#64 := by
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases hj7 : j < 7
    · simp [hj7]
    · have hpow : (2 : Nat)^7 ≤ 2^j := Nat.pow_le_pow_right (by omega) (by omega)
      have hbit : (b &&& 0x7f).toUInt64.toBitVec[j] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hd_lt hpow)
      rw [hbit, Bool.and_false]
  have hadd : (acc.toBitVec <<< 7) ||| (b &&& 0x7f).toUInt64.toBitVec =
      (acc.toBitVec <<< 7) + (b &&& 0x7f).toUInt64.toBitVec :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  change ((acc.toBitVec <<< (7#64 % 64)) ||| (b &&& 0x7f).toUInt64.toBitVec).toNat = _
  have h7 : (7#64 : BitVec 64) % 64 = 7#64 := by decide
  rw [h7, show acc.toBitVec <<< (7#64 : BitVec 64) = acc.toBitVec <<< 7 from rfl,
    hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have hlt : acc.toNat * 2^7 < 2^64 := by omega
  change (acc.toNat * 2^7 % 2^64 + (b &&& 0x7f).toUInt64.toNat) % 2^64 = _
  rw [Nat.mod_eq_of_lt hlt, hd]
  omega

private theorem u64_shl8_or_toNat (acc : UInt64) (b : UInt8) (hacc : acc.toNat < 2^56) :
    ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
  have hd : b.toUInt64.toNat = b.toNat := by rw [UInt8.toNat_toUInt64]
  have hblt : b.toNat < 256 := b.toBitVec.isLt
  have hd_lt : b.toUInt64.toNat < 256 := by omega
  have hdisj : (acc.toBitVec <<< 8) &&& b.toUInt64.toBitVec = 0#64 := by
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases hj8 : j < 8
    · simp [hj8]
    · have hpow : (2 : Nat)^8 ≤ 2^j := Nat.pow_le_pow_right (by omega) (by omega)
      have hbit : b.toUInt64.toBitVec[j] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hd_lt hpow)
      rw [hbit, Bool.and_false]
  have hadd : (acc.toBitVec <<< 8) ||| b.toUInt64.toBitVec =
      (acc.toBitVec <<< 8) + b.toUInt64.toBitVec :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  change ((acc.toBitVec <<< (8#64 % 64)) ||| b.toUInt64.toBitVec).toNat = _
  have h8 : (8#64 : BitVec 64) % 64 = 8#64 := by decide
  rw [h8, show acc.toBitVec <<< (8#64 : BitVec 64) = acc.toBitVec <<< 8 from rfl,
    hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have hlt : acc.toNat * 2^8 < 2^64 := by omega
  change (acc.toNat * 2^8 % 2^64 + b.toUInt64.toNat) % 2^64 = _
  rw [Nat.mod_eq_of_lt hlt, hd]
  omega

private theorem u8_or_128_toNat (x : UInt8) (hx : x.toNat < 128) :
    (x ||| 0x80).toNat = 128 + x.toNat := by
  have hdisj : x.toBitVec &&& 128#8 = 0#8 := by
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp
    | 7, _ =>
      have hbit : x.toBitVec[7] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow hx
      simp [hbit]
  have hadd : x.toBitVec ||| 128#8 = x.toBitVec + 128#8 :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  change (x.toBitVec ||| 128#8).toNat = _
  rw [hadd, BitVec.toNat_add]
  have : (128#8 : BitVec 8).toNat = 128 := rfl
  change (x.toNat + 128) % 256 = _
  omega

private theorem u64_shr_toNat (v : UInt64) (k : Nat) (hk : k < 64) :
    (v >>> UInt64.ofNat k).toNat = v.toNat / 2^k := by
  change (v.toBitVec >>> ((UInt64.ofNat k).toBitVec % 64)).toNat = _
  have hmod : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hk]
  change (v.toBitVec >>> ((UInt64.ofNat k).toBitVec % 64).toNat).toNat = _
  rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u8_cont_of_toNat (b : UInt8) (v : UInt64) (k : Nat) (hk : k < 64)
    (hge : ¬(b < 0x80)) (hmod : (v.toNat / 2^k) % 128 = b.toNat % 128) :
    (((v >>> UInt64.ofNat k) &&& 0x7f).toUInt8 ||| 0x80) = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((((v >>> UInt64.ofNat k) &&& 0x7f).toUInt8 ||| 0x80)).toNat = b.toNat
  have hx : (((v >>> UInt64.ofNat k) &&& 0x7f).toUInt8).toNat = (v.toNat / 2^k) % 128 := by
    rw [UInt64.toNat_toUInt8, u64_and_127_toNat, u64_shr_toNat v k hk]
    omega
  rw [u8_or_128_toNat _ (by omega), hx, hmod]
  have hbge : 128 ≤ b.toNat := by
    change ¬(b.toNat < 128) at hge; omega
  have hblt : b.toNat < 256 := b.toBitVec.isLt
  omega

private theorem u8_last7_of_toNat (b : UInt8) (v : UInt64)
    (hlt : b < 0x80) (hmod : v.toNat % 128 = b.toNat) :
    (v &&& 0x7f).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((v &&& 0x7f).toUInt8).toNat = b.toNat
  rw [UInt64.toNat_toUInt8, u64_and_127_toNat, hmod]
  have hblt : b.toNat < 128 := hlt
  omega

private theorem u8_last8_of_toNat (b : UInt8) (v : UInt64)
    (hmod : v.toNat % 256 = b.toNat) :
    (v &&& 0xff).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((v &&& 0xff).toUInt8).toNat = b.toNat
  rw [UInt64.toNat_toUInt8, u64_and_255_toNat, hmod]
  have hblt : b.toNat < 256 := b.toBitVec.isLt
  omega

theorem specEncodeVarint_length_eq (v : UInt64) :
    (specEncodeVarint v).length = varintEncodedLen v := by
  unfold specEncodeVarint varintEncodedLen
  repeat (split <;> try rfl)

private theorem specEncodeVarint_len_cases (v : UInt64) :
    ((specEncodeVarint v).length = 1 ↔ v ≤ 0x7f) ∧
    ((specEncodeVarint v).length = 2 ↔ ¬(v ≤ 0x7f) ∧ v ≤ 0x3fff) ∧
    ((specEncodeVarint v).length = 3 ↔ ¬(v ≤ 0x3fff) ∧ v ≤ 0x1fffff) ∧
    ((specEncodeVarint v).length = 4 ↔ ¬(v ≤ 0x1fffff) ∧ v ≤ 0x0fffffff) ∧
    ((specEncodeVarint v).length = 5 ↔ ¬(v ≤ 0x0fffffff) ∧ v ≤ 0x07ffffffff) ∧
    ((specEncodeVarint v).length = 6 ↔ ¬(v ≤ 0x07ffffffff) ∧ v ≤ 0x03ffffffffff) ∧
    ((specEncodeVarint v).length = 7 ↔ ¬(v ≤ 0x03ffffffffff) ∧ v ≤ 0x01ffffffffffff) ∧
    ((specEncodeVarint v).length = 8 ↔ ¬(v ≤ 0x01ffffffffffff) ∧ v ≤ 0x00ffffffffffffff) ∧
    ((specEncodeVarint v).length = 9 ↔ ¬(v ≤ 0x00ffffffffffffff)) := by
  rw [specEncodeVarint_length_eq]
  unfold varintEncodedLen
  by_cases h1 : v ≤ 0x7f
  · simp only [h1, ↓reduceIte, false_iff, not_true_eq_false, false_and, true_and,
      show ¬(1 = 2) by decide, show ¬(1 = 3) by decide, show ¬(1 = 4) by decide,
      show ¬(1 = 5) by decide, show ¬(1 = 6) by decide, show ¬(1 = 7) by decide,
      show ¬(1 = 8) by decide, show ¬(1 = 9) by decide, not_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h1 (by decide)) h
  · by_cases h2 : v ≤ 0x3fff
    · simp only [h1, h2, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
        true_and, false_and, and_true, show ¬(2 = 1) by decide, show ¬(2 = 3) by decide,
        show ¬(2 = 4) by decide, show ¬(2 = 5) by decide, show ¬(2 = 6) by decide,
        show ¬(2 = 7) by decide, show ¬(2 = 8) by decide, show ¬(2 = 9) by decide, not_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h2 (by decide)) h
    · by_cases h3 : v ≤ 0x1fffff
      · simp only [h1, h2, h3, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
          true_and, false_and, and_true, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
          show ¬(3 = 4) by decide, show ¬(3 = 5) by decide, show ¬(3 = 6) by decide,
          show ¬(3 = 7) by decide, show ¬(3 = 8) by decide, show ¬(3 = 9) by decide, not_and]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h3 (by decide)) h
      · by_cases h4 : v ≤ 0x0fffffff
        · simp only [h1, h2, h3, h4, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
            true_and, false_and, and_true, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
            show ¬(4 = 3) by decide, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide,
            show ¬(4 = 7) by decide, show ¬(4 = 8) by decide, show ¬(4 = 9) by decide, not_and]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h4 (by decide)) h
        · by_cases h5 : v ≤ 0x07ffffffff
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
              true_and, false_and, and_true, show ¬(5 = 1) by decide, show ¬(5 = 2) by decide,
              show ¬(5 = 3) by decide, show ¬(5 = 4) by decide, show ¬(5 = 6) by decide,
              show ¬(5 = 7) by decide, show ¬(5 = 8) by decide, show ¬(5 = 9) by decide, not_and]
            refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h5 (by decide)) h
          · by_cases h6 : v ≤ 0x03ffffffffff
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
                true_and, false_and, and_true, show ¬(6 = 1) by decide, show ¬(6 = 2) by decide,
                show ¬(6 = 3) by decide, show ¬(6 = 4) by decide, show ¬(6 = 5) by decide,
                show ¬(6 = 7) by decide, show ¬(6 = 8) by decide, show ¬(6 = 9) by decide, not_and]
              refine ⟨?_, ?_⟩ <;> intro h <;> exact absurd (Nat.le_trans h6 (by decide)) h
            · by_cases h7 : v ≤ 0x01ffffffffffff
              · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, false_iff, not_false_eq_true, not_true_eq_false,
                  true_and, false_and, and_true, show ¬(7 = 1) by decide, show ¬(7 = 2) by decide,
                  show ¬(7 = 3) by decide, show ¬(7 = 4) by decide, show ¬(7 = 5) by decide,
                  show ¬(7 = 6) by decide, show ¬(7 = 8) by decide, show ¬(7 = 9) by decide]
                intro h; exact absurd (Nat.le_trans h7 (by decide)) h
              · by_cases h8 : v ≤ 0x00ffffffffffffff
                · simp [h1, h2, h3, h4, h5, h6, h7, h8]
                · simp [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ui64_not_le_of_not_le {v a b : UInt64} (h : ¬(v ≤ b)) (hab : a ≤ b) : ¬(v ≤ a) :=
  fun hva => h (Nat.le_trans hva hab)

/-- Any canonical-length varint decoding uniquely recovers the exact encoded bytes. -/
private theorem specDecodeVarint_canonical_unique (bs : List UInt8) (v : UInt64) (used : Nat)
    (hdec : specDecodeVarint bs = some (v, used))
    (hlen : used = (specEncodeVarint v).length) :
    specEncodeVarint v = bs.take used := by
  unfold specDecodeVarint at hdec
  rcases bs with _ | ⟨b0, bs1⟩
  · simp [specDecodeVarintAux] at hdec
  · simp only [specDecodeVarintAux] at hdec
    have ha0 : (((0 : UInt64) <<< 7) ||| (b0 &&& 0x7f).toUInt64).toNat = b0.toNat % 128 := by
      simpa using u64_shl7_or_toNat 0 b0 (by decide)
    by_cases h0 : b0 < 0x80
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      have hle1 : (((0 : UInt64) <<< 7) ||| (b0 &&& 0x7f).toUInt64) ≤ 0x7f := by
        change (((0 : UInt64) <<< 7) ||| (b0 &&& 0x7f).toUInt64).toNat ≤ 127; omega
      simp only [specEncodeVarint, hle1, ↓reduceIte, List.take_succ_cons, List.take_zero]
      congr 1
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((((0 : UInt64) <<< 7) ||| (b0 &&& 0x7f).toUInt64).toUInt8).toNat = b0.toNat
      rw [UInt64.toNat_toUInt8, ha0]
      have : b0.toNat < 128 := h0
      omega
    · simp only [h0, ↓reduceIte] at hdec
      rcases bs1 with _ | ⟨b1, bs2⟩
      · simp [specDecodeVarintAux] at hdec
      · simp only [specDecodeVarintAux] at hdec
        set a1 := ((0 : UInt64) <<< 7) ||| (b0 &&& 0x7f).toUInt64
        have ha1 : ((a1 <<< 7) ||| (b1 &&& 0x7f).toUInt64).toNat = (b0.toNat % 128) * 128 + b1.toNat % 128 := by
          rw [u64_shl7_or_toNat a1 b1 (by omega), ha0]
        by_cases h1 : b1 < 0x80
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
          rcases hdec with ⟨rfl, rfl⟩
          have ⟨hgt1, hle2⟩ := (specEncodeVarint_len_cases _).2.1.1 hlen.symm
          simp only [specEncodeVarint, hgt1, hle2, ↓reduceIte, List.take_succ_cons, List.take_zero]
          congr 1
          · exact u8_cont_of_toNat b0 _ 7 (by decide) h0 (by rw [ha1]; omega)
          · congr 1; exact u8_last7_of_toNat b1 _ h1 (by rw [ha1]; have : b1.toNat < 128 := h1; omega)
        · simp only [h1, ↓reduceIte] at hdec
          rcases bs2 with _ | ⟨b2, bs3⟩
          · simp [specDecodeVarintAux] at hdec
          · simp only [specDecodeVarintAux] at hdec
            set a2 := (a1 <<< 7) ||| (b1 &&& 0x7f).toUInt64
            have ha2 : ((a2 <<< 7) ||| (b2 &&& 0x7f).toUInt64).toNat =
                ((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128 := by
              rw [u64_shl7_or_toNat a2 b2 (by omega), ha1]
            by_cases h2 : b2 < 0x80
            · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
              rcases hdec with ⟨rfl, rfl⟩
              have ⟨hgt2, hle3⟩ := (specEncodeVarint_len_cases _).2.2.1.1 hlen.symm
              have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
              simp only [specEncodeVarint, hgt1, hgt2, hle3, ↓reduceIte, List.take_succ_cons, List.take_zero]
              congr 1
              · exact u8_cont_of_toNat b0 _ 14 (by decide) h0 (by rw [ha2]; omega)
              · congr 1
                · exact u8_cont_of_toNat b1 _ 7 (by decide) h1 (by rw [ha2]; omega)
                · congr 1; exact u8_last7_of_toNat b2 _ h2 (by rw [ha2]; have : b2.toNat < 128 := h2; omega)
            · simp only [h2, ↓reduceIte] at hdec
              rcases bs3 with _ | ⟨b3, bs4⟩
              · simp [specDecodeVarintAux] at hdec
              · simp only [specDecodeVarintAux] at hdec
                set a3 := (a2 <<< 7) ||| (b2 &&& 0x7f).toUInt64
                have ha3 : ((a3 <<< 7) ||| (b3 &&& 0x7f).toUInt64).toNat =
                    (((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128 := by
                  rw [u64_shl7_or_toNat a3 b3 (by omega), ha2]
                by_cases h3 : b3 < 0x80
                · simp only [h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
                  rcases hdec with ⟨rfl, rfl⟩
                  have ⟨hgt3, hle4⟩ := (specEncodeVarint_len_cases _).2.2.2.1.1 hlen.symm
                  have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                  have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                  simp only [specEncodeVarint, hgt1, hgt2, hgt3, hle4, ↓reduceIte, List.take_succ_cons, List.take_zero]
                  congr 1
                  · exact u8_cont_of_toNat b0 _ 21 (by decide) h0 (by rw [ha3]; omega)
                  · congr 1
                    · exact u8_cont_of_toNat b1 _ 14 (by decide) h1 (by rw [ha3]; omega)
                    · congr 1
                      · exact u8_cont_of_toNat b2 _ 7 (by decide) h2 (by rw [ha3]; omega)
                      · congr 1; exact u8_last7_of_toNat b3 _ h3 (by rw [ha3]; have : b3.toNat < 128 := h3; omega)
                · simp only [h3, ↓reduceIte] at hdec
                  rcases bs4 with _ | ⟨b4, bs5⟩
                  · simp [specDecodeVarintAux] at hdec
                  · simp only [specDecodeVarintAux] at hdec
                    set a4 := (a3 <<< 7) ||| (b3 &&& 0x7f).toUInt64
                    have ha4 : ((a4 <<< 7) ||| (b4 &&& 0x7f).toUInt64).toNat =
                        ((((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128) * 128 + b4.toNat % 128 := by
                      rw [u64_shl7_or_toNat a4 b4 (by omega), ha3]
                    by_cases h4 : b4 < 0x80
                    · simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
                      rcases hdec with ⟨rfl, rfl⟩
                      have ⟨hgt4, hle5⟩ := (specEncodeVarint_len_cases _).2.2.2.2.1.1 hlen.symm
                      have hgt3 := ui64_not_le_of_not_le hgt4 (by decide : (0x1fffff : UInt64) ≤ 0x0fffffff)
                      have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                      have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                      simp only [specEncodeVarint, hgt1, hgt2, hgt3, hgt4, hle5, ↓reduceIte, List.take_succ_cons, List.take_zero]
                      congr 1
                      · exact u8_cont_of_toNat b0 _ 28 (by decide) h0 (by rw [ha4]; omega)
                      · congr 1
                        · exact u8_cont_of_toNat b1 _ 21 (by decide) h1 (by rw [ha4]; omega)
                        · congr 1
                          · exact u8_cont_of_toNat b2 _ 14 (by decide) h2 (by rw [ha4]; omega)
                          · congr 1
                            · exact u8_cont_of_toNat b3 _ 7 (by decide) h3 (by rw [ha4]; omega)
                            · congr 1; exact u8_last7_of_toNat b4 _ h4 (by rw [ha4]; have : b4.toNat < 128 := h4; omega)
                    · simp only [h4, ↓reduceIte] at hdec
                      rcases bs5 with _ | ⟨b5, bs6⟩
                      · simp [specDecodeVarintAux] at hdec
                      · simp only [specDecodeVarintAux] at hdec
                        set a5 := (a4 <<< 7) ||| (b4 &&& 0x7f).toUInt64
                        have ha5 : ((a5 <<< 7) ||| (b5 &&& 0x7f).toUInt64).toNat =
                            (((((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128) * 128 + b4.toNat % 128) * 128 + b5.toNat % 128 := by
                          rw [u64_shl7_or_toNat a5 b5 (by omega), ha4]
                        by_cases h5 : b5 < 0x80
                        · simp only [h5, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
                          rcases hdec with ⟨rfl, rfl⟩
                          have ⟨hgt5, hle6⟩ := (specEncodeVarint_len_cases _).2.2.2.2.2.1.1 hlen.symm
                          have hgt4 := ui64_not_le_of_not_le hgt5 (by decide : (0x0fffffff : UInt64) ≤ 0x07ffffffff)
                          have hgt3 := ui64_not_le_of_not_le hgt4 (by decide : (0x1fffff : UInt64) ≤ 0x0fffffff)
                          have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                          have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                          simp only [specEncodeVarint, hgt1, hgt2, hgt3, hgt4, hgt5, hle6, ↓reduceIte, List.take_succ_cons, List.take_zero]
                          congr 1
                          · exact u8_cont_of_toNat b0 _ 35 (by decide) h0 (by rw [ha5]; omega)
                          · congr 1
                            · exact u8_cont_of_toNat b1 _ 28 (by decide) h1 (by rw [ha5]; omega)
                            · congr 1
                              · exact u8_cont_of_toNat b2 _ 21 (by decide) h2 (by rw [ha5]; omega)
                              · congr 1
                                · exact u8_cont_of_toNat b3 _ 14 (by decide) h3 (by rw [ha5]; omega)
                                · congr 1
                                  · exact u8_cont_of_toNat b4 _ 7 (by decide) h4 (by rw [ha5]; omega)
                                  · congr 1; exact u8_last7_of_toNat b5 _ h5 (by rw [ha5]; have : b5.toNat < 128 := h5; omega)
                        · simp only [h5, ↓reduceIte] at hdec
                          rcases bs6 with _ | ⟨b6, bs7⟩
                          · simp [specDecodeVarintAux] at hdec
                          · simp only [specDecodeVarintAux] at hdec
                            set a6 := (a5 <<< 7) ||| (b5 &&& 0x7f).toUInt64
                            have ha6 : ((a6 <<< 7) ||| (b6 &&& 0x7f).toUInt64).toNat =
                                ((((((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128) * 128 + b4.toNat % 128) * 128 + b5.toNat % 128) * 128 + b6.toNat % 128 := by
                              rw [u64_shl7_or_toNat a6 b6 (by omega), ha5]
                            by_cases h6 : b6 < 0x80
                            · simp only [h6, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
                              rcases hdec with ⟨rfl, rfl⟩
                              have ⟨hgt6, hle7⟩ := (specEncodeVarint_len_cases _).2.2.2.2.2.2.1.1 hlen.symm
                              have hgt5 := ui64_not_le_of_not_le hgt6 (by decide : (0x07ffffffff : UInt64) ≤ 0x03ffffffffff)
                              have hgt4 := ui64_not_le_of_not_le hgt5 (by decide : (0x0fffffff : UInt64) ≤ 0x07ffffffff)
                              have hgt3 := ui64_not_le_of_not_le hgt4 (by decide : (0x1fffff : UInt64) ≤ 0x0fffffff)
                              have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                              have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                              simp only [specEncodeVarint, hgt1, hgt2, hgt3, hgt4, hgt5, hgt6, hle7, ↓reduceIte, List.take_succ_cons, List.take_zero]
                              congr 1
                              · exact u8_cont_of_toNat b0 _ 42 (by decide) h0 (by rw [ha6]; omega)
                              · congr 1
                                · exact u8_cont_of_toNat b1 _ 35 (by decide) h1 (by rw [ha6]; omega)
                                · congr 1
                                  · exact u8_cont_of_toNat b2 _ 28 (by decide) h2 (by rw [ha6]; omega)
                                  · congr 1
                                    · exact u8_cont_of_toNat b3 _ 21 (by decide) h3 (by rw [ha6]; omega)
                                    · congr 1
                                      · exact u8_cont_of_toNat b4 _ 14 (by decide) h4 (by rw [ha6]; omega)
                                      · congr 1
                                        · exact u8_cont_of_toNat b5 _ 7 (by decide) h5 (by rw [ha6]; omega)
                                        · congr 1; exact u8_last7_of_toNat b6 _ h6 (by rw [ha6]; have : b6.toNat < 128 := h6; omega)
                            · simp only [h6, ↓reduceIte] at hdec
                              rcases bs7 with _ | ⟨b7, bs8⟩
                              · simp [specDecodeVarintAux] at hdec
                              · simp only [specDecodeVarintAux] at hdec
                                set a7 := (a6 <<< 7) ||| (b6 &&& 0x7f).toUInt64
                                have ha7 : ((a7 <<< 7) ||| (b7 &&& 0x7f).toUInt64).toNat =
                                    (((((((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128) * 128 + b4.toNat % 128) * 128 + b5.toNat % 128) * 128 + b6.toNat % 128) * 128 + b7.toNat % 128 := by
                                  rw [u64_shl7_or_toNat a7 b7 (by omega), ha6]
                                by_cases h7 : b7 < 0x80
                                · simp only [h7, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
                                  rcases hdec with ⟨rfl, rfl⟩
                                  have ⟨hgt7, hle8⟩ := (specEncodeVarint_len_cases _).2.2.2.2.2.2.2.1.1 hlen.symm
                                  have hgt6 := ui64_not_le_of_not_le hgt7 (by decide : (0x03ffffffffff : UInt64) ≤ 0x01ffffffffffff)
                                  have hgt5 := ui64_not_le_of_not_le hgt6 (by decide : (0x07ffffffff : UInt64) ≤ 0x03ffffffffff)
                                  have hgt4 := ui64_not_le_of_not_le hgt5 (by decide : (0x0fffffff : UInt64) ≤ 0x07ffffffff)
                                  have hgt3 := ui64_not_le_of_not_le hgt4 (by decide : (0x1fffff : UInt64) ≤ 0x0fffffff)
                                  have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                                  have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                                  simp only [specEncodeVarint, hgt1, hgt2, hgt3, hgt4, hgt5, hgt6, hgt7, hle8, ↓reduceIte, List.take_succ_cons, List.take_zero]
                                  congr 1
                                  · exact u8_cont_of_toNat b0 _ 49 (by decide) h0 (by rw [ha7]; omega)
                                  · congr 1
                                    · exact u8_cont_of_toNat b1 _ 42 (by decide) h1 (by rw [ha7]; omega)
                                    · congr 1
                                      · exact u8_cont_of_toNat b2 _ 35 (by decide) h2 (by rw [ha7]; omega)
                                      · congr 1
                                        · exact u8_cont_of_toNat b3 _ 28 (by decide) h3 (by rw [ha7]; omega)
                                        · congr 1
                                          · exact u8_cont_of_toNat b4 _ 21 (by decide) h4 (by rw [ha7]; omega)
                                          · congr 1
                                            · exact u8_cont_of_toNat b5 _ 14 (by decide) h5 (by rw [ha7]; omega)
                                            · congr 1
                                              · exact u8_cont_of_toNat b6 _ 7 (by decide) h6 (by rw [ha7]; omega)
                                              · congr 1; exact u8_last7_of_toNat b7 _ h7 (by rw [ha7]; have : b7.toNat < 128 := h7; omega)
                                · simp only [h7, ↓reduceIte] at hdec
                                  rcases bs8 with _ | ⟨b8, bs9⟩
                                  · simp [specDecodeVarintAux] at hdec
                                  · change some (_, 9) = some (v, used) at hdec
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hdec
                                    rcases hdec with ⟨rfl, rfl⟩
                                    set a8 := (a7 <<< 7) ||| (b7 &&& 0x7f).toUInt64
                                    have ha8 : ((a8 <<< 8) ||| b8.toUInt64).toNat =
                                        ((((((((b0.toNat % 128) * 128 + b1.toNat % 128) * 128 + b2.toNat % 128) * 128 + b3.toNat % 128) * 128 + b4.toNat % 128) * 128 + b5.toNat % 128) * 128 + b6.toNat % 128) * 128 + b7.toNat % 128) * 256 + b8.toNat := by
                                      rw [u64_shl8_or_toNat a8 b8 (by omega), ha7]
                                    set a9 := (a8 <<< 8) ||| b8.toUInt64
                                    have hgt8 := (specEncodeVarint_len_cases a9).2.2.2.2.2.2.2.2.1 hlen.symm
                                    have hgt7 := ui64_not_le_of_not_le hgt8 (by decide : (0x01ffffffffffff : UInt64) ≤ 0x00ffffffffffffff)
                                    have hgt6 := ui64_not_le_of_not_le hgt7 (by decide : (0x03ffffffffff : UInt64) ≤ 0x01ffffffffffff)
                                    have hgt5 := ui64_not_le_of_not_le hgt6 (by decide : (0x07ffffffff : UInt64) ≤ 0x03ffffffffff)
                                    have hgt4 := ui64_not_le_of_not_le hgt5 (by decide : (0x0fffffff : UInt64) ≤ 0x07ffffffff)
                                    have hgt3 := ui64_not_le_of_not_le hgt4 (by decide : (0x1fffff : UInt64) ≤ 0x0fffffff)
                                    have hgt2 := ui64_not_le_of_not_le hgt3 (by decide : (0x3fff : UInt64) ≤ 0x1fffff)
                                    have hgt1 := ui64_not_le_of_not_le hgt2 (by decide : (0x7f : UInt64) ≤ 0x3fff)
                                    change specEncodeVarint a9 = _
                                    unfold specEncodeVarint
                                    simp only [hgt1, hgt2, hgt3, hgt4, hgt5, hgt6, hgt7, hgt8, ↓reduceIte]
                                    change _ = [b0, b1, b2, b3, b4, b5, b6, b7, b8]
                                    have hb8lt : b8.toNat < 256 := b8.toBitVec.isLt
                                    congr 1
                                    · exact u8_cont_of_toNat b0 _ 57 (by decide) h0 (by rw [ha8]; omega)
                                    · congr 1
                                      · exact u8_cont_of_toNat b1 _ 50 (by decide) h1 (by rw [ha8]; omega)
                                      · congr 1
                                        · exact u8_cont_of_toNat b2 _ 43 (by decide) h2 (by rw [ha8]; omega)
                                        · congr 1
                                          · exact u8_cont_of_toNat b3 _ 36 (by decide) h3 (by rw [ha8]; omega)
                                          · congr 1
                                            · exact u8_cont_of_toNat b4 _ 29 (by decide) h4 (by rw [ha8]; omega)
                                            · congr 1
                                              · exact u8_cont_of_toNat b5 _ 22 (by decide) h5 (by rw [ha8]; omega)
                                              · congr 1
                                                · exact u8_cont_of_toNat b6 _ 15 (by decide) h6 (by rw [ha8]; omega)
                                                · congr 1
                                                  · exact u8_cont_of_toNat b7 _ 8 (by decide) h7 (by rw [ha8]; omega)
                                                  · congr 1; exact u8_last8_of_toNat b8 _ (by rw [ha8]; omega)

/-- Exact semantic refinement of Aeneas-generated `decode_record` against
    human-owned `VSqlite.Specs.Record.decode` on EVERY `&[u8]` slice. -/
theorem decode_record_refines_spec (input : Slice Std.U8) :
    decode_record input ⦃ r =>
      match decode (u8List input.val) with
      | none => ∃ e, r = core.result.Result.Err e
      | some vs => ∃ out, r = core.result.Result.Ok out ∧ toSpecValues out.val = vs ⦄ := by
  unfold decode_record
  have hv := VSqlite.Proofs.Varint.decode_varint_refines_spec input
  step with hv
  cases hspec_v : specDecodeVarint (u8List input.val) with
  | none =>
    have hspec_v' : specDecodeVarint (input.val.map u8ToUInt8) = none := hspec_v
    rw [hspec_v'] at r_post
    rw [r_post]
    simp only [WP.spec_ok, decode, hspec_v]
    exact ⟨Error.UnexpectedEof, rfl⟩
  | some p =>
    rcases p with ⟨hs_spec, used⟩
    have hspec_v' : specDecodeVarint (input.val.map u8ToUInt8) = some (hs_spec, used) := hspec_v
    rw [hspec_v'] at r_post
    rcases r_post with ⟨header_size_u64, size_len, rfl, hhs_eq, hlen_eq⟩
    dsimp only
    have he := VSqlite.Proofs.Varint.encode_varint_refines_spec header_size_u64 (Array.repeat 9#usize 0#u8)
    step with he as ⟨ canonical_len, canonical_out, canonical_len_post, _ ⟩
    have hbounds : 1 ≤ used ∧ used ≤ (u8List input.val).length := specDecodeVarint_bounds hspec_v
    have hcanon_len : canonical_len.val = (specEncodeVarint hs_spec).length := by
      rw [← hhs_eq]; exact canonical_len_post
    split
    · rename_i hne_bool
      simp only [WP.spec_ok]
      have hne_len : canonical_len ≠ size_len := by simpa using hne_bool
      have hne_nat : used ≠ (specEncodeVarint hs_spec).length := by
        intro heq
        exact hne_len (UScalar.eq_of_val_eq (by omega))
      have hcan_false : canonicalVarint (u8List input.val) hs_spec used = false := by
        simp [canonicalVarint, hne_nat]
      simp only [decode, hspec_v, hcan_false, Bool.not_false, true_or, ↓reduceIte]
      exact ⟨Error.Corrupt, rfl⟩
    · rename_i hne_bool
      have heq_nat : used = (specEncodeVarint hs_spec).length := by
        have hval_eq : canonical_len.val = size_len.val := by simpa using hne_bool
        omega
      have hcan_true : canonicalVarint (u8List input.val) hs_spec used = true := by
        simp only [canonicalVarint, heq_nat, beq_self_eq_true, Bool.and_true, beq_iff_eq]
        rw [← heq_nat]
        exact specDecodeVarint_canonical_unique (u8List input.val) hs_spec used hspec_v heq_nat
      step -- i ← UScalar.cast .U64 size_len
      have hi_val : i.val = used := by rw [i_post, usize_cast_u64_val, hlen_eq]
      have hhs_val : header_size_u64.val = hs_spec.toNat := by rw [← hhs_eq]; rfl
      by_cases hlt_hs : header_size_u64 < i
      · simp only [hlt_hs, ↓reduceIte, WP.spec_ok]
        have hlt_nat : hs_spec.toNat < used := by scalar_tac
        simp only [decode, hspec_v, hcan_true, Bool.not_true, hlt_nat, true_or]
        exact ⟨Error.Corrupt, rfl⟩
      · simp only [hlt_hs, ↓reduceIte]
        have hge_nat : ¬(hs_spec.toNat < used) := by scalar_tac
        step -- i2 ← UScalar.cast .U64 input.len
        have hi2_val : i2.val = input.length := by rw [i2_post, usize_cast_u64_val]; rfl
        by_cases hgt_hs : header_size_u64 > i2
        · simp only [hgt_hs, ↓reduceIte, WP.spec_ok]
          have hgt_nat : hs_spec.toNat > (u8List input.val).length := by
            simp only [u8List, List.length_map]
            have : input.val.length = input.length := rfl
            scalar_tac
          simp only [decode, hspec_v, hcan_true, Bool.not_true, false_or, hge_nat, hgt_nat]
          exact ⟨Error.Corrupt, rfl⟩
        · simp only [hgt_hs, ↓reduceIte]
          have hle_nat : ¬(hs_spec.toNat > (u8List input.val).length) := by
            simp only [u8List, List.length_map]
            have : input.val.length = input.length := rfl
            scalar_tac
          step -- i3 ← UScalar.cast .Usize header_size_u64
          step -- i4 ← UScalar.cast .Usize header_size_u64
          have hi3_val : i3.val = hs_spec.toNat := by
            rw [i3_post, u64_cast_usize_val header_size_u64 (by scalar_tac), hhs_val]
          have hi4_val : i4.val = hs_spec.toNat := by
            rw [i4_post, u64_cast_usize_val header_size_u64 (by scalar_tac), hhs_val]
          have hcap : (alloc.vec.Vec.new RecordValue).length + (i3.val - size_len.val) < Std.Usize.max := by
            have hnew : (alloc.vec.Vec.new RecordValue).length = 0 := by simp
            have hilen : input.length ≤ Std.Usize.max := input.property
            have hulen : (u8List input.val).length = input.length := by
              simp [u8List]
            omega
          have hdv := decode_values_spec input (i3.val - size_len.val) size_len i3 i4
            (alloc.vec.Vec.new RecordValue) (by omega) (by scalar_tac) (by scalar_tac) rfl hcap
          have hnew_spec : (toSpecValues (alloc.vec.Vec.new RecordValue).val).reverse = [] := by
            simp [toSpecValues]
          rw [hi3_val, hi4_val, hlen_eq, hnew_spec] at hdv
          simp only [decode, hspec_v, hcan_true, Bool.not_true, false_or, hge_nat, hle_nat]
          exact Aeneas.Std.WP.spec_mono hdv (fun r hr => by
            cases hres : decodeValues (((u8List input.val).take hs_spec.toNat).drop used)
                ((u8List input.val).drop hs_spec.toNat) [] with
            | none => rw [hres] at hr; exact hr
            | some p =>
              rcases p with ⟨vs, rest⟩
              rw [hres] at hr
              by_cases hemp : rest.isEmpty
              · simp [hemp] at hr ⊢; exact hr
              · simp [hemp] at hr ⊢; exact hr)

theorem returns_of_spec {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    Returns r := by
  cases hr : r with
  | ret x => exact ⟨x, rfl⟩
  | vis e k => rw [hr] at h; exact False.elim ((WP.spec_vis e k).1 h)
  | div => rw [hr] at h; exact False.elim (WP.spec_div.1 h)

/-- The translated Rust record decoder never panics, traps arithmetic, or
    diverges on any byte slice; format failures are returned as `Error`. -/
theorem decode_record_total (input : Slice Std.U8) :
    Returns (decode_record input) :=
  returns_of_spec (decode_record_refines_spec input)


end VSqlite.Proofs.Record
