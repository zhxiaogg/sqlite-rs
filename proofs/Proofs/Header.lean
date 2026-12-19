/-
  Formal proofs for the SQLite3 100-byte database file header codec.
  Directly verifies the Aeneas-translated Rust functions
  `vsqlite_core.header.decode_header`, `vsqlite_core.header.encode_header`,
  `vsqlite_core.header.is_valid_header`, and `vsqlite_core.header.is_valid_page_size`
  from `Proofs.Generated.VsqliteCore` against `Specs.Header`.
-/
import Aeneas
import Specs.Header
import Proofs.Generated.VsqliteCore

open Aeneas Aeneas.Std Result
open vsqlite_core vsqlite_core.header
open VSqlite.Specs

namespace VSqlite.Proofs.Header

/-! ### Validity predicate mirroring `Specs.Header.isValidHeaderSpec` -/

def ValidPageSize (ps : Nat) : Prop :=
  ps = 512 ∨ ps = 1024 ∨ ps = 2048 ∨ ps = 4096 ∨
  ps = 8192 ∨ ps = 16384 ∨ ps = 32768 ∨ ps = 65536

def ValidHeader (hdr : DatabaseHeader) : Prop :=
  ValidPageSize hdr.page_size.val ∧
  (1 ≤ hdr.write_version.val) ∧
  (hdr.read_version.val = 1 ∨ hdr.read_version.val = 2) ∧
  (hdr.page_size.val - hdr.reserved_space.val ≥ 480) ∧
  (hdr.schema_format.val ≤ 4) ∧
  (hdr.text_encoding.val = 1 ∨ hdr.text_encoding.val = 2 ∨ hdr.text_encoding.val = 3 ∨
    (hdr.text_encoding.val = 0 ∧ hdr.schema_format.val = 0)) ∧
  (hdr.largest_root_btree_page.val ≠ 0 ∨ hdr.incremental_vacuum_mode.val = 0)

/-- Canonical projection from Aeneas-generated `DatabaseHeader` to human-owned `Specs.HeaderSpec`. -/
def toHeaderSpec (hdr : DatabaseHeader) : HeaderSpec :=
  { pageSize := UInt32.ofBitVec hdr.page_size.bv
  , writeVersion := UInt8.ofBitVec hdr.write_version.bv
  , readVersion := UInt8.ofBitVec hdr.read_version.bv
  , reservedSpace := UInt8.ofBitVec hdr.reserved_space.bv
  , fileChangeCounter := UInt32.ofBitVec hdr.file_change_counter.bv
  , databaseSizePages := UInt32.ofBitVec hdr.database_size_pages.bv
  , firstFreelistTrunkPage := UInt32.ofBitVec hdr.first_freelist_trunk_page.bv
  , totalFreelistPages := UInt32.ofBitVec hdr.total_freelist_pages.bv
  , schemaCookie := UInt32.ofBitVec hdr.schema_cookie.bv
  , schemaFormat := UInt32.ofBitVec hdr.schema_format.bv
  , defaultPageCacheSize := UInt32.ofBitVec hdr.default_page_cache_size.bv
  , largestRootBtreePage := UInt32.ofBitVec hdr.largest_root_btree_page.bv
  , textEncoding := UInt32.ofBitVec hdr.text_encoding.bv
  , userVersion := UInt32.ofBitVec hdr.user_version.bv
  , incrementalVacuumMode := UInt32.ofBitVec hdr.incremental_vacuum_mode.bv
  , applicationId := UInt32.ofBitVec hdr.application_id.bv
  , versionValidFor := UInt32.ofBitVec hdr.version_valid_for.bv
  , sqliteVersionNumber := UInt32.ofBitVec hdr.sqlite_version_number.bv }

/-! ### Low-level big-endian bit-packing helper lemmas -/

private theorem bv16_and_255_toNat (x : BitVec 16) : (x &&& 255#16).toNat = x.toNat % 256 := by
  have h : (255#16 : BitVec 16) = BitVec.ofNat 16 (2^8 - 1) := rfl
  rw [h, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

private theorem bv32_and_255_toNat (x : BitVec 32) : (x &&& 255#32).toNat = x.toNat % 256 := by
  have h : (255#32 : BitVec 32) = BitVec.ofNat 32 (2^8 - 1) := rfl
  rw [h, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

private theorem bv16_shl8_or_toNat (a d : BitVec 16) (ha : a.toNat < 256) (hd : d.toNat < 256) :
    ((a <<< 8) ||| d).toNat = a.toNat * 256 + d.toNat := by
  have hdisj : (a <<< 8) &&& d = 0#16 := by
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
    symm; exact BitVec.add_eq_or_of_and_eq_zero (a <<< 8) d hdisj
  rw [hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have : a.toNat * 2^8 < 2^16 := by omega
  omega

private theorem bv32_pack4_toNat (b0 b1 b2 b3 : BitVec 32)
    (h0 : b0.toNat < 256) (h1 : b1.toNat < 256) (h2 : b2.toNat < 256) (h3 : b3.toNat < 256) :
    ((((b0 <<< 24) ||| (b1 <<< 16)) ||| (b2 <<< 8)) ||| b3).toNat =
      ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
  have hlt_bit : ∀ (x : BitVec 32) (k : Nat) (hk : k < 32), x.toNat < 256 → 8 ≤ k → x[k] = false := by
    intro x k hk hx hk8
    rw [BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hk8))
  have hd01 : (b0 <<< 24) &&& (b1 <<< 16) = 0#32 := by
    ext k hk; simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h24 : k < 24
    · simp [h24]
    · have hk16 : ¬(k < 16) := by omega
      simp [hk16, hlt_bit b1 (k - 16) (by omega) h1 (by omega)]
  have hd012 : ((b0 <<< 24) ||| (b1 <<< 16)) &&& (b2 <<< 8) = 0#32 := by
    ext k hk; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h16 : k < 16
    · have h24 : k < 24 := by omega
      simp [h16, h24]
    · have hk8 : ¬(k < 8) := by omega
      simp [hk8, hlt_bit b2 (k - 8) (by omega) h2 (by omega)]
  have hd0123 : (((b0 <<< 24) ||| (b1 <<< 16)) ||| (b2 <<< 8)) &&& b3 = 0#32 := by
    ext k hk; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h8 : k < 8
    · have h16 : k < 16 := by omega
      have h24 : k < 24 := by omega
      simp [h8, h16, h24]
    · simp [hlt_bit b3 k hk h3 (by omega)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd0123,
      ← BitVec.add_eq_or_of_and_eq_zero _ _ hd012,
      ← BitVec.add_eq_or_of_and_eq_zero _ _ hd01]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem u8_cast_u16_val (b : Std.U8) : (UScalar.cast .U16 b).val = b.val := by
  change (b.bv.setWidth 16).toNat = b.bv.toNat
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by decide))

private theorem u8_cast_u32_val (b : Std.U8) : (UScalar.cast .U32 b).val = b.val := by
  change (b.bv.setWidth 32).toNat = b.bv.toNat
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by decide))

private theorem u16_cast_u8_val (x : Std.U16) : (UScalar.cast .U8 x).val = x.val % 256 := by
  change (x.bv.setWidth 8).toNat = x.bv.toNat % 256
  simp [BitVec.toNat_setWidth]

private theorem u32_cast_u8_val (x : Std.U32) : (UScalar.cast .U8 x).val = x.val % 256 := by
  change (x.bv.setWidth 8).toNat = x.bv.toNat % 256
  simp [BitVec.toNat_setWidth]

private theorem u16_cast_u32_val (x : Std.U16) : (UScalar.cast .U32 x).val = x.val := by
  change (x.bv.setWidth 32).toNat = x.bv.toNat
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))

private theorem u32_cast_u16_val (x : Std.U32) : (UScalar.cast .U16 x).val = x.val % 65536 := by
  change (x.bv.setWidth 16).toNat = x.bv.toNat % 65536
  simp [BitVec.toNat_setWidth]

private theorem u16_shr_val (v : Std.U16) (k : Nat) (s : Std.U16)
    (hs : s.bv = v.bv >>> k) : s.val = v.val / 2^k := by
  change s.bv.toNat = v.bv.toNat / 2^k
  rw [hs, BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_eq_div_pow v.bv.toNat k

private theorem u32_shr_val (v : Std.U32) (k : Nat) (s : Std.U32)
    (hs : s.bv = v.bv >>> k) : s.val = v.val / 2^k := by
  change s.bv.toNat = v.bv.toNat / 2^k
  rw [hs, BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_eq_div_pow v.bv.toNat k

private theorem u16_and_255_val (x : Std.U16) : (x &&& 255#u16).val = x.val % 256 := by
  change (x.bv &&& 255#16).toNat = x.bv.toNat % 256
  exact bv16_and_255_toNat x.bv

private theorem u32_and_255_val (x : Std.U32) : (x &&& 255#u32).val = x.val % 256 := by
  change (x.bv &&& 255#32).toNat = x.bv.toNat % 256
  exact bv32_and_255_toNat x.bv

/-! ### `@[step]` specifications for helper functions in `vsqlite_core::header` -/

@[step]
theorem is_valid_page_size_spec (page_size : Std.U32) :
    is_valid_page_size page_size ⦃ b => b = true ↔ ValidPageSize page_size.val ⦄ := by
  unfold is_valid_page_size ValidPageSize
  step*

set_option maxHeartbeats 800000 in
@[step]
theorem is_valid_header_spec (hdr : DatabaseHeader) :
    is_valid_header hdr ⦃ b => b = true ↔ ValidHeader hdr ⦄ := by
  unfold is_valid_header MIN_USABLE_PAGE_SIZE ValidHeader
  step*
  all_goals
    have hres : i.val = hdr.reserved_space.val := by rw [i_post, u8_cast_u32_val]
    have hres_lt : hdr.reserved_space.val < 256 := hdr.reserved_space.bv.isLt
    have hps : ValidPageSize hdr.page_size.val := b_post.mp ‹b = true›
    unfold ValidPageSize at hps
    scalar_tac

@[step]
theorem read_u16_be_spec (input : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + 1 < input.length) :
    read_u16_be input offset ⦃ r =>
      r.val = (input.val[offset.val]'(by scalar_tac)).val * 256 +
              (input.val[offset.val + 1]'(by scalar_tac)).val ⦄ := by
  unfold read_u16_be
  step*
  have hi1 : i1.val = (input.val[offset.val]'(by scalar_tac)).val := by
    rw [i1_post, u8_cast_u16_val, congrArg UScalar.val i_post]
  have hi5 : i5.val = (input.val[offset.val + 1]'(by scalar_tac)).val := by
    rw [i5_post, u8_cast_u16_val, congrArg UScalar.val i4_post]
    congr 2
  have hi1_lt : i1.val < 256 := by rw [hi1]; exact (input.val[offset.val]'(by scalar_tac)).bv.isLt
  have hi5_lt : i5.val < 256 := by rw [hi5]; exact (input.val[offset.val + 1]'(by scalar_tac)).bv.isLt
  have h2 : (i2.bv : BitVec 16) = (i1.bv : BitVec 16) <<< 8 := i2_post1
  change ((i2.bv : BitVec 16) ||| (i5.bv : BitVec 16)).toNat = _
  rw [h2, bv16_shl8_or_toNat i1.bv i5.bv hi1_lt hi5_lt]
  change i1.val * 256 + i5.val = _
  rw [hi1, hi5]

@[step]
theorem read_u32_be_spec (input : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + 3 < input.length) :
    read_u32_be input offset ⦃ r =>
      r.val = (((input.val[offset.val]'(by scalar_tac)).val * 256 +
                (input.val[offset.val + 1]'(by scalar_tac)).val) * 256 +
                (input.val[offset.val + 2]'(by scalar_tac)).val) * 256 +
                (input.val[offset.val + 3]'(by scalar_tac)).val ⦄ := by
  unfold read_u32_be
  step*
  have hb0 : i1.val = (input.val[offset.val]'(by scalar_tac)).val := by
    rw [i1_post, u8_cast_u32_val, congrArg UScalar.val i_post]
  have hb1 : i5.val = (input.val[offset.val + 1]'(by scalar_tac)).val := by
    rw [i5_post, u8_cast_u32_val, congrArg UScalar.val i4_post]; congr 2
  have hb2 : i10.val = (input.val[offset.val + 2]'(by scalar_tac)).val := by
    rw [i10_post, u8_cast_u32_val, congrArg UScalar.val i9_post]; congr 2
  have hb3 : i15.val = (input.val[offset.val + 3]'(by scalar_tac)).val := by
    rw [i15_post, u8_cast_u32_val, congrArg UScalar.val i14_post]; congr 2
  have hlt0 : i1.bv.toNat < 256 := by change i1.val < 256; rw [hb0]; exact (input.val[offset.val]'(by scalar_tac)).bv.isLt
  have hlt1 : i5.bv.toNat < 256 := by change i5.val < 256; rw [hb1]; exact (input.val[offset.val + 1]'(by scalar_tac)).bv.isLt
  have hlt2 : i10.bv.toNat < 256 := by change i10.val < 256; rw [hb2]; exact (input.val[offset.val + 2]'(by scalar_tac)).bv.isLt
  have hlt3 : i15.bv.toNat < 256 := by change i15.val < 256; rw [hb3]; exact (input.val[offset.val + 3]'(by scalar_tac)).bv.isLt
  have h2 : (i2.bv : BitVec 32) = (i1.bv : BitVec 32) <<< 24 := i2_post1
  have h6 : (i6.bv : BitVec 32) = (i5.bv : BitVec 32) <<< 16 := i6_post1
  have h7 : (i7.bv : BitVec 32) = (i2.bv : BitVec 32) ||| (i6.bv : BitVec 32) := i7_post1
  have h11 : (i11.bv : BitVec 32) = (i10.bv : BitVec 32) <<< 8 := i11_post1
  have h12 : (i12.bv : BitVec 32) = (i7.bv : BitVec 32) ||| (i11.bv : BitVec 32) := i12_post1
  change ((i12.bv : BitVec 32) ||| (i15.bv : BitVec 32)).toNat = _
  rw [h12, h7, h2, h6, h11, bv32_pack4_toNat i1.bv i5.bv i10.bv i15.bv hlt0 hlt1 hlt2 hlt3]
  change ((i1.val * 256 + i5.val) * 256 + i10.val) * 256 + i15.val = _
  rw [hb0, hb1, hb2, hb3]

@[step]
theorem write_u16_be_spec (out : Array Std.U8 100#usize) (offset : Std.Usize) (value : Std.U16)
    (h : offset.val + 1 < 100) :
    write_u16_be out offset value ⦃ out' =>
      (out'.val[offset.val]'(by scalar_tac)).val = value.val / 256 ∧
      (out'.val[offset.val + 1]'(by scalar_tac)).val = value.val % 256 ∧
      (∀ (j : Nat) (hj : j < 100), j ≠ offset.val → j ≠ offset.val + 1 →
        (out'.val[j]'(by scalar_tac)) = (out.val[j]'(by scalar_tac))) ⦄ := by
  unfold write_u16_be
  step*
  have hi1 : i1.val = value.val / 256 := by
    rw [i1_post, u16_cast_u8_val, u16_shr_val value 8 i i_post1]
    have : value.val < 65536 := value.bv.isLt
    omega
  have hi4 : i4.val = value.val % 256 := by
    rw [i4_post, u16_cast_u8_val, UScalar.eq_of_val_eq i2_post, u16_and_255_val]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp_lists [out'_post, out1_post, i3_post]; exact hi1
  · simp_lists [out'_post, out1_post, i3_post]; exact hi4
  · intro j hj hne0 hne1
    simp_lists [out'_post, out1_post, i3_post]

@[step]
theorem write_u32_be_spec (out : Array Std.U8 100#usize) (offset : Std.Usize) (value : Std.U32)
    (h : offset.val + 3 < 100) :
    write_u32_be out offset value ⦃ out' =>
      (out'.val[offset.val]'(by scalar_tac)).val = value.val / 2^24 ∧
      (out'.val[offset.val + 1]'(by scalar_tac)).val = (value.val / 2^16) % 256 ∧
      (out'.val[offset.val + 2]'(by scalar_tac)).val = (value.val / 2^8) % 256 ∧
      (out'.val[offset.val + 3]'(by scalar_tac)).val = value.val % 256 ∧
      (∀ (j : Nat) (hj : j < 100),
        j ≠ offset.val → j ≠ offset.val + 1 → j ≠ offset.val + 2 → j ≠ offset.val + 3 →
        (out'.val[j]'(by scalar_tac)) = (out.val[j]'(by scalar_tac))) ⦄ := by
  unfold write_u32_be
  step*
  have hi1 : i1.val = value.val / 2^24 := by
    rw [i1_post, u32_cast_u8_val, u32_shr_val value 24 i i_post1]
    have : value.val < 2^32 := value.bv.isLt
    omega
  have hi5 : i5.val = (value.val / 2^16) % 256 := by
    rw [i5_post, u32_cast_u8_val, UScalar.eq_of_val_eq i3_post, u32_and_255_val, u32_shr_val value 16 i2 i2_post1]
    omega
  have hi9 : i9.val = (value.val / 2^8) % 256 := by
    rw [i9_post, u32_cast_u8_val, UScalar.eq_of_val_eq i7_post, u32_and_255_val, u32_shr_val value 8 i6 i6_post1]
    omega
  have hi12 : i12.val = value.val % 256 := by
    rw [i12_post, u32_cast_u8_val, UScalar.eq_of_val_eq i10_post, u32_and_255_val]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_lists [out'_post, out3_post, out2_post, out1_post, i4_post, i8_post, i11_post]; exact hi1
  · simp_lists [out'_post, out3_post, out2_post, out1_post, i4_post, i8_post, i11_post]; exact hi5
  · simp_lists [out'_post, out3_post, out2_post, out1_post, i4_post, i8_post, i11_post]; exact hi9
  · simp_lists [out'_post, out3_post, out2_post, out1_post, i4_post, i8_post, i11_post]; exact hi12
  · intro j hj hne0 hne1 hne2 hne3
    simp_lists [out'_post, out3_post, out2_post, out1_post, i4_post, i8_post, i11_post]

@[step]
theorem check_magic_prefix_spec (input : Slice Std.U8) (h : 16 ≤ input.length) :
    check_magic_prefix input ⦃ b =>
      b = true ↔
        ((input.val[0]'(by scalar_tac)) = 83#u8 ∧ (input.val[1]'(by scalar_tac)) = 81#u8 ∧
         (input.val[2]'(by scalar_tac)) = 76#u8 ∧ (input.val[3]'(by scalar_tac)) = 105#u8 ∧
         (input.val[4]'(by scalar_tac)) = 116#u8 ∧ (input.val[5]'(by scalar_tac)) = 101#u8 ∧
         (input.val[6]'(by scalar_tac)) = 32#u8 ∧ (input.val[7]'(by scalar_tac)) = 102#u8 ∧
         (input.val[8]'(by scalar_tac)) = 111#u8 ∧ (input.val[9]'(by scalar_tac)) = 114#u8 ∧
         (input.val[10]'(by scalar_tac)) = 109#u8 ∧ (input.val[11]'(by scalar_tac)) = 97#u8 ∧
         (input.val[12]'(by scalar_tac)) = 116#u8 ∧ (input.val[13]'(by scalar_tac)) = 32#u8 ∧
         (input.val[14]'(by scalar_tac)) = 51#u8 ∧ (input.val[15]'(by scalar_tac)) = 0#u8) ⦄ := by
  unfold check_magic_prefix
  step*

set_option maxHeartbeats 400000 in
@[step]
theorem check_reserved_zeroes_spec (input : Slice Std.U8) (h : 92 ≤ input.length) :
    check_reserved_zeroes input ⦃ b =>
      b = true ↔ (∀ (j : Nat) (hj : 72 ≤ j ∧ j < 92), (input.val[j]'(by scalar_tac)) = 0#u8) ⦄ := by
  unfold check_reserved_zeroes
  step*
  · constructor
    · intro h91 j hj
      have : j = 72 ∨ j = 73 ∨ j = 74 ∨ j = 75 ∨ j = 76 ∨ j = 77 ∨ j = 78 ∨ j = 79 ∨
             j = 80 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84 ∨ j = 85 ∨ j = 86 ∨ j = 87 ∨
             j = 88 ∨ j = 89 ∨ j = 90 ∨ j = 91 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp_all
    · intro hz
      have := hz 91 ⟨by omega, by omega⟩
      simp_all

/-! ### Top-level verification theorems directly on Rust `decode_header` & `encode_header` -/

/-- Total, panic-free decoding of arbitrary `&[u8]` inputs by `decode_header`:
    - Never panics on any slice
    - Returns `Err UnexpectedEof` when `input.length < 100`
    - Any decoded `Ok hdr` satisfies all SQLite3 header invariants (`ValidHeader hdr`). -/
theorem decode_header_total (input : Slice Std.U8) :
    decode_header input ⦃ r =>
      (input.length < 100 → r = core.result.Result.Err Error.UnexpectedEof) ∧
      (∀ hdr, r = core.result.Result.Ok hdr → ValidHeader hdr) ⦄ := by
  unfold decode_header SQLITE_HEADER_SIZE
  step*
  by_cases hps : page_size_raw = 1#u16
  · simp only [hps, ↓reduceIte]; step*
  · simp only [hps, ↓reduceIte]; step*

set_option maxHeartbeats 800000 in
/-- Total, panic-free encoding by `encode_header` on any `DatabaseHeader` and `[u8; 100]`:
    succeeds with `Ok ()` iff `ValidHeader hdr`. -/
theorem encode_header_total (hdr : DatabaseHeader) (out : Array Std.U8 100#usize) :
    encode_header hdr out ⦃ r _out' =>
      r = core.result.Result.Ok () ↔ ValidHeader hdr ⦄ := by
  unfold encode_header
  step*
  by_cases hps : hdr.page_size = 65536#u32
  · simp only [hps, ↓reduceIte]; step*
  · simp only [hps, ↓reduceIte]; step*

/-! ### Byte-level layout predicate & end-to-end Rust header round-trip proof -/

private def HasU32BE (bs : List Std.U8) (off : Nat) (v : Std.U32) (h : off + 3 < bs.length) : Prop :=
  (bs[off]'(by omega)).val = v.val / 2^24 ∧
  (bs[off + 1]'(by omega)).val = (v.val / 2^16) % 256 ∧
  (bs[off + 2]'(by omega)).val = (v.val / 2^8) % 256 ∧
  (bs[off + 3]'(by omega)).val = v.val % 256

private def EncodedHeaderBytes (hdr : DatabaseHeader) (arr : Array Std.U8 100#usize) : Prop :=
  let bs := arr.val
  have hlen : bs.length = 100 := arr.property
  (bs[0]'(by omega)) = 83#u8 ∧ (bs[1]'(by omega)) = 81#u8 ∧
  (bs[2]'(by omega)) = 76#u8 ∧ (bs[3]'(by omega)) = 105#u8 ∧
  (bs[4]'(by omega)) = 116#u8 ∧ (bs[5]'(by omega)) = 101#u8 ∧
  (bs[6]'(by omega)) = 32#u8 ∧ (bs[7]'(by omega)) = 102#u8 ∧
  (bs[8]'(by omega)) = 111#u8 ∧ (bs[9]'(by omega)) = 114#u8 ∧
  (bs[10]'(by omega)) = 109#u8 ∧ (bs[11]'(by omega)) = 97#u8 ∧
  (bs[12]'(by omega)) = 116#u8 ∧ (bs[13]'(by omega)) = 32#u8 ∧
  (bs[14]'(by omega)) = 51#u8 ∧ (bs[15]'(by omega)) = 0#u8 ∧
  (let ps_raw := if hdr.page_size.val = 65536 then 1 else hdr.page_size.val
   (bs[16]'(by omega)).val = ps_raw / 256 ∧ (bs[17]'(by omega)).val = ps_raw % 256) ∧
  (bs[18]'(by omega)) = hdr.write_version ∧
  (bs[19]'(by omega)) = hdr.read_version ∧
  (bs[20]'(by omega)) = hdr.reserved_space ∧
  (bs[21]'(by omega)) = 64#u8 ∧
  (bs[22]'(by omega)) = 32#u8 ∧
  (bs[23]'(by omega)) = 32#u8 ∧
  HasU32BE bs 24 hdr.file_change_counter (by omega) ∧
  HasU32BE bs 28 hdr.database_size_pages (by omega) ∧
  HasU32BE bs 32 hdr.first_freelist_trunk_page (by omega) ∧
  HasU32BE bs 36 hdr.total_freelist_pages (by omega) ∧
  HasU32BE bs 40 hdr.schema_cookie (by omega) ∧
  HasU32BE bs 44 hdr.schema_format (by omega) ∧
  HasU32BE bs 48 hdr.default_page_cache_size (by omega) ∧
  HasU32BE bs 52 hdr.largest_root_btree_page (by omega) ∧
  HasU32BE bs 56 hdr.text_encoding (by omega) ∧
  HasU32BE bs 60 hdr.user_version (by omega) ∧
  HasU32BE bs 64 hdr.incremental_vacuum_mode (by omega) ∧
  HasU32BE bs 68 hdr.application_id (by omega) ∧
  (∀ (j : Nat) (hj : 72 ≤ j ∧ j < 92), (bs[j]'(by omega)) = 0#u8) ∧
  HasU32BE bs 92 hdr.version_valid_for (by omega) ∧
  HasU32BE bs 96 hdr.sqlite_version_number (by omega)

private theorem u32_reconstruct_be (v : Std.U32) :
    (((v.val / 2^24 * 256 + (v.val / 2^16) % 256) * 256 +
      (v.val / 2^8) % 256) * 256 + v.val % 256) = v.val := by
  have hlt : v.val < 2^32 := v.bv.isLt
  omega

private theorem u32_from_be_eq (arr : Array Std.U8 100#usize) (off : Nat) (r v : Std.U32)
    (hoff : off + 3 < 100)
    (hr : r.val = (((arr.to_slice.val[off]'(by scalar_tac)).val * 256 +
                    (arr.to_slice.val[off + 1]'(by scalar_tac)).val) * 256 +
                    (arr.to_slice.val[off + 2]'(by scalar_tac)).val) * 256 +
                    (arr.to_slice.val[off + 3]'(by scalar_tac)).val)
    (h0 : (arr.val[off]'(by scalar_tac)).val = v.val / 2^24)
    (h1 : (arr.val[off + 1]'(by scalar_tac)).val = (v.val / 2^16) % 256)
    (h2 : (arr.val[off + 2]'(by scalar_tac)).val = (v.val / 2^8) % 256)
    (h3 : (arr.val[off + 3]'(by scalar_tac)).val = v.val % 256) :
    r = v := by
  apply UScalar.eq_of_val_eq
  rw [hr]
  have e0 : (arr.to_slice.val[off]'(by scalar_tac)) = (arr.val[off]'(by scalar_tac)) := by simp [Array.to_slice]
  have e1 : (arr.to_slice.val[off + 1]'(by scalar_tac)) = (arr.val[off + 1]'(by scalar_tac)) := by simp [Array.to_slice]
  have e2 : (arr.to_slice.val[off + 2]'(by scalar_tac)) = (arr.val[off + 2]'(by scalar_tac)) := by simp [Array.to_slice]
  have e3 : (arr.to_slice.val[off + 3]'(by scalar_tac)) = (arr.val[off + 3]'(by scalar_tac)) := by simp [Array.to_slice]
  rw [e0, e1, e2, e3, h0, h1, h2, h3]
  exact u32_reconstruct_be v

set_option maxHeartbeats 1000000 in
private theorem decode_header_of_encoded (hdr : DatabaseHeader) (arr : Array Std.U8 100#usize)
    (hvalid : ValidHeader hdr) (henc : EncodedHeaderBytes hdr arr) :
    decode_header (Array.to_slice arr) ⦃ r => r = core.result.Result.Ok hdr ⦄ := by
  rcases henc with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
    ⟨hps0, hps1⟩, hwv, hrv, hres, hf1, hf2, hf3,
    ⟨hfcc0, hfcc1, hfcc2, hfcc3⟩,
    ⟨hds0, hds1, hds2, hds3⟩,
    ⟨hfl0, hfl1, hfl2, hfl3⟩,
    ⟨htfl0, htfl1, htfl2, htfl3⟩,
    ⟨hsc0, hsc1, hsc2, hsc3⟩,
    ⟨hsf0, hsf1, hsf2, hsf3⟩,
    ⟨hdpc0, hdpc1, hdpc2, hdpc3⟩,
    ⟨hlrb0, hlrb1, hlrb2, hlrb3⟩,
    ⟨hte0, hte1, hte2, hte3⟩,
    ⟨huv0, huv1, huv2, huv3⟩,
    ⟨hiv0, hiv1, hiv2, hiv3⟩,
    ⟨haid0, haid1, haid2, haid3⟩,
    hzeros,
    ⟨hvvf0, hvvf1, hvvf2, hvvf3⟩,
    ⟨hsver0, hsver1, hsver2, hsver3⟩⟩
  unfold decode_header SQLITE_HEADER_SIZE
  step*
  · exfalso; scalar_tac
  · have hps_eq : (if page_size_raw = 1#u16 then ok 65536#u32 else ok (UScalar.cast .U32 page_size_raw)) = ok hdr.page_size := by
      have hvp : ValidPageSize hdr.page_size.val := hvalid.1
      unfold ValidPageSize at hvp
      have hraw_def : page_size_raw.val = (arr.val[16]'(by scalar_tac)).val * 256 + (arr.val[17]'(by scalar_tac)).val := by
        simpa [Array.to_slice] using page_size_raw_post
      by_cases h64k : hdr.page_size.val = 65536
      · simp only [h64k, ↓reduceIte] at hps0 hps1
        have hraw1 : page_size_raw = 1#u16 := UScalar.eq_of_val_eq (by rw [hraw_def, hps0, hps1]; rfl)
        simp only [hraw1, ↓reduceIte]
        congr 1; exact UScalar.eq_of_val_eq (by show 65536 = hdr.page_size.val; omega)
      · simp only [h64k, ↓reduceIte] at hps0 hps1
        have hraw_val : page_size_raw.val = hdr.page_size.val := by rw [hraw_def, hps0, hps1]; omega
        have hne1 : page_size_raw ≠ 1#u16 := by
          intro h1; have : page_size_raw.val = 1 := congrArg UScalar.val h1; omega
        simp only [hne1, ↓reduceIte]
        congr 1; apply UScalar.eq_of_val_eq; rw [u16_cast_u32_val, hraw_val]
    rw [hps_eq]
    step*
    · exfalso; simp_all [Array.to_slice]
    · exfalso; simp_all [Array.to_slice]
    · exfalso; simp_all [Array.to_slice]
    · have hrec :
        ({ page_size := hdr.page_size
         , write_version := write_version
         , read_version := read_version
         , reserved_space := reserved_space
         , file_change_counter := i1
         , database_size_pages := i2
         , first_freelist_trunk_page := i3
         , total_freelist_pages := i4
         , schema_cookie := i5
         , schema_format := i6
         , default_page_cache_size := i7
         , largest_root_btree_page := i8
         , text_encoding := i9
         , user_version := i10
         , incremental_vacuum_mode := i11
         , application_id := i12
         , version_valid_for := i13
         , sqlite_version_number := i14 } : DatabaseHeader) = hdr := by
        cases hdr
        congr 1
        · rw [write_version_post]; simpa [Array.to_slice] using hwv
        · rw [read_version_post]; simpa [Array.to_slice] using hrv
        · rw [reserved_space_post]; simpa [Array.to_slice] using hres
        · exact u32_from_be_eq arr 24 i1 _ (by omega) i1_post hfcc0 hfcc1 hfcc2 hfcc3
        · exact u32_from_be_eq arr 28 i2 _ (by omega) i2_post hds0 hds1 hds2 hds3
        · exact u32_from_be_eq arr 32 i3 _ (by omega) i3_post hfl0 hfl1 hfl2 hfl3
        · exact u32_from_be_eq arr 36 i4 _ (by omega) i4_post htfl0 htfl1 htfl2 htfl3
        · exact u32_from_be_eq arr 40 i5 _ (by omega) i5_post hsc0 hsc1 hsc2 hsc3
        · exact u32_from_be_eq arr 44 i6 _ (by omega) i6_post hsf0 hsf1 hsf2 hsf3
        · exact u32_from_be_eq arr 48 i7 _ (by omega) i7_post hdpc0 hdpc1 hdpc2 hdpc3
        · exact u32_from_be_eq arr 52 i8 _ (by omega) i8_post hlrb0 hlrb1 hlrb2 hlrb3
        · exact u32_from_be_eq arr 56 i9 _ (by omega) i9_post hte0 hte1 hte2 hte3
        · exact u32_from_be_eq arr 60 i10 _ (by omega) i10_post huv0 huv1 huv2 huv3
        · exact u32_from_be_eq arr 64 i11 _ (by omega) i11_post hiv0 hiv1 hiv2 hiv3
        · exact u32_from_be_eq arr 68 i12 _ (by omega) i12_post haid0 haid1 haid2 haid3
        · exact u32_from_be_eq arr 92 i13 _ (by omega) i13_post hvvf0 hvvf1 hvvf2 hvvf3
        · exact u32_from_be_eq arr 96 i14 _ (by omega) i14_post hsver0 hsver1 hsver2 hsver3
      rw [hrec]
    · exfalso
      have hrec :
        ({ page_size := hdr.page_size
         , write_version := write_version
         , read_version := read_version
         , reserved_space := reserved_space
         , file_change_counter := i1
         , database_size_pages := i2
         , first_freelist_trunk_page := i3
         , total_freelist_pages := i4
         , schema_cookie := i5
         , schema_format := i6
         , default_page_cache_size := i7
         , largest_root_btree_page := i8
         , text_encoding := i9
         , user_version := i10
         , incremental_vacuum_mode := i11
         , application_id := i12
         , version_valid_for := i13
         , sqlite_version_number := i14 } : DatabaseHeader) = hdr := by
        cases hdr
        congr 1
        · rw [write_version_post]; simpa [Array.to_slice] using hwv
        · rw [read_version_post]; simpa [Array.to_slice] using hrv
        · rw [reserved_space_post]; simpa [Array.to_slice] using hres
        · exact u32_from_be_eq arr 24 i1 _ (by omega) i1_post hfcc0 hfcc1 hfcc2 hfcc3
        · exact u32_from_be_eq arr 28 i2 _ (by omega) i2_post hds0 hds1 hds2 hds3
        · exact u32_from_be_eq arr 32 i3 _ (by omega) i3_post hfl0 hfl1 hfl2 hfl3
        · exact u32_from_be_eq arr 36 i4 _ (by omega) i4_post htfl0 htfl1 htfl2 htfl3
        · exact u32_from_be_eq arr 40 i5 _ (by omega) i5_post hsc0 hsc1 hsc2 hsc3
        · exact u32_from_be_eq arr 44 i6 _ (by omega) i6_post hsf0 hsf1 hsf2 hsf3
        · exact u32_from_be_eq arr 48 i7 _ (by omega) i7_post hdpc0 hdpc1 hdpc2 hdpc3
        · exact u32_from_be_eq arr 52 i8 _ (by omega) i8_post hlrb0 hlrb1 hlrb2 hlrb3
        · exact u32_from_be_eq arr 56 i9 _ (by omega) i9_post hte0 hte1 hte2 hte3
        · exact u32_from_be_eq arr 60 i10 _ (by omega) i10_post huv0 huv1 huv2 huv3
        · exact u32_from_be_eq arr 64 i11 _ (by omega) i11_post hiv0 hiv1 hiv2 hiv3
        · exact u32_from_be_eq arr 68 i12 _ (by omega) i12_post haid0 haid1 haid2 haid3
        · exact u32_from_be_eq arr 92 i13 _ (by omega) i13_post hvvf0 hvvf1 hvvf2 hvvf3
        · exact u32_from_be_eq arr 96 i14 _ (by omega) i14_post hsver0 hsver1 hsver2 hsver3
      rw [hrec] at b2_post
      exact ‹¬b2 = true› (b2_post.mpr hvalid)
    · exfalso; apply ‹¬b1 = true›; exact b1_post.mpr (by simpa [Array.to_slice] using hzeros)
  · exfalso; apply ‹¬b = true›
    exact b_post.mpr (by simpa [Array.to_slice] using
      (⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15⟩ :
        arr.val[0] = 83#u8 ∧ arr.val[1] = 81#u8 ∧ arr.val[2] = 76#u8 ∧ arr.val[3] = 105#u8 ∧
        arr.val[4] = 116#u8 ∧ arr.val[5] = 101#u8 ∧ arr.val[6] = 32#u8 ∧ arr.val[7] = 102#u8 ∧
        arr.val[8] = 111#u8 ∧ arr.val[9] = 114#u8 ∧ arr.val[10] = 109#u8 ∧ arr.val[11] = 97#u8 ∧
        arr.val[12] = 116#u8 ∧ arr.val[13] = 32#u8 ∧ arr.val[14] = 51#u8 ∧ arr.val[15] = 0#u8))

private theorem arr100_len (a : Array Std.U8 100#usize) : a.val.length = 100 := by
  have h := a.property
  simp

private theorem arr100_get_set (a : Array Std.U8 100#usize) (k : Std.Usize) (x : Std.U8)
    (j : Nat) (h : j < (a.set k x).val.length) :
    ((a.set k x).val[j]'h) =
      if j = k.val then x else (a.val[j]'(by simpa using h)) := by
  by_cases heq : j = k.val
  · subst heq; simp_lists
  · simp only [heq, ↓reduceIte]; simp_lists

private theorem arr100_pres_u32 (a a' : Array Std.U8 100#usize) (off : Nat)
    (h : ∀ (j : Nat) (hj : j < 100), j ≠ off → j ≠ off + 1 → j ≠ off + 2 → j ≠ off + 3 →
      (a'.val[j]'(by rw [arr100_len]; exact hj)) = (a.val[j]'(by rw [arr100_len]; exact hj)))
    (j : Nat) (hj : j < 100) (hrange : j < off ∨ off + 4 ≤ j) :
    (a'.val[j]'(by rw [arr100_len]; exact hj)) = (a.val[j]'(by rw [arr100_len]; exact hj)) :=
  h j hj (by omega) (by omega) (by omega) (by omega)

private theorem hasU32BE_of_eq (a a' : Array Std.U8 100#usize) (off : Nat) (v : Std.U32)
    (hoff : off + 3 < 100)
    (heq : ∀ (j : Nat) (hj1 : off ≤ j) (hj2 : j < off + 4),
      (a'.val[j]'(by rw [arr100_len]; omega)) = (a.val[j]'(by rw [arr100_len]; omega)))
    (h : HasU32BE a.val off v (by rw [arr100_len]; omega)) :
    HasU32BE a'.val off v (by rw [arr100_len]; omega) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq off (by omega) (by omega)]; exact h0
  · rw [heq (off + 1) (by omega) (by omega)]; exact h1
  · rw [heq (off + 2) (by omega) (by omega)]; exact h2
  · rw [heq (off + 3) (by omega) (by omega)]; exact h3

private theorem hasU32BE_pres_u32 (a a' : Array Std.U8 100#usize) (off woff : Nat) (v : Std.U32)
    (hoff : off + 3 < 100) (hdisj : off + 4 ≤ woff ∨ woff + 4 ≤ off)
    (hpres : ∀ (j : Nat) (hj : j < 100), j ≠ woff → j ≠ woff + 1 → j ≠ woff + 2 → j ≠ woff + 3 →
      (a'.val[j]'(by rw [arr100_len]; exact hj)) = (a.val[j]'(by rw [arr100_len]; exact hj)))
    (h : HasU32BE a.val off v (by rw [arr100_len]; omega)) :
    HasU32BE a'.val off v (by rw [arr100_len]; omega) :=
  hasU32BE_of_eq a a' off v hoff (fun j hj1 hj2 => arr100_pres_u32 a a' woff hpres j (by omega) (by omega)) h

private theorem arr100_magic_bytes (out : Array Std.U8 100#usize) :
    let a := (((((((((((((((out.set 0#usize 83#u8).set 1#usize 81#u8).set 2#usize 76#u8).set
      3#usize 105#u8).set 4#usize 116#u8).set 5#usize 101#u8).set 6#usize 32#u8).set
      7#usize 102#u8).set 8#usize 111#u8).set 9#usize 114#u8).set 10#usize 109#u8).set
      11#usize 97#u8).set 12#usize 116#u8).set 13#usize 32#u8).set 14#usize 51#u8).set 15#usize 0#u8
    (a.val[0]'(by rw [arr100_len]; omega)) = 83#u8 ∧
    (a.val[1]'(by rw [arr100_len]; omega)) = 81#u8 ∧
    (a.val[2]'(by rw [arr100_len]; omega)) = 76#u8 ∧
    (a.val[3]'(by rw [arr100_len]; omega)) = 105#u8 ∧
    (a.val[4]'(by rw [arr100_len]; omega)) = 116#u8 ∧
    (a.val[5]'(by rw [arr100_len]; omega)) = 101#u8 ∧
    (a.val[6]'(by rw [arr100_len]; omega)) = 32#u8 ∧
    (a.val[7]'(by rw [arr100_len]; omega)) = 102#u8 ∧
    (a.val[8]'(by rw [arr100_len]; omega)) = 111#u8 ∧
    (a.val[9]'(by rw [arr100_len]; omega)) = 114#u8 ∧
    (a.val[10]'(by rw [arr100_len]; omega)) = 109#u8 ∧
    (a.val[11]'(by rw [arr100_len]; omega)) = 97#u8 ∧
    (a.val[12]'(by rw [arr100_len]; omega)) = 116#u8 ∧
    (a.val[13]'(by rw [arr100_len]; omega)) = 32#u8 ∧
    (a.val[14]'(by rw [arr100_len]; omega)) = 51#u8 ∧
    (a.val[15]'(by rw [arr100_len]; omega)) = 0#u8 := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [a]; simp only [arr100_get_set]; norm_num

private theorem arr100_meta_bytes (out : Array Std.U8 100#usize) (wv rv rs : Std.U8) :
    let a := (((((out.set 18#usize wv).set 19#usize rv).set 20#usize rs).set
      21#usize 64#u8).set 22#usize 32#u8).set 23#usize 32#u8
    (a.val[18]'(by rw [arr100_len]; omega)) = wv ∧
    (a.val[19]'(by rw [arr100_len]; omega)) = rv ∧
    (a.val[20]'(by rw [arr100_len]; omega)) = rs ∧
    (a.val[21]'(by rw [arr100_len]; omega)) = 64#u8 ∧
    (a.val[22]'(by rw [arr100_len]; omega)) = 32#u8 ∧
    (a.val[23]'(by rw [arr100_len]; omega)) = 32#u8 ∧
    (∀ (j : Nat) (hj : j < 18), (a.val[j]'(by rw [arr100_len]; omega)) = (out.val[j]'(by rw [arr100_len]; omega))) := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · dsimp only [a]; simp only [arr100_get_set]; norm_num
  · intro j hj
    dsimp only [a]; simp only [arr100_get_set]
    split_ifs <;> first | rfl | (exfalso; scalar_tac)

private theorem arr100_reserved_bytes (out : Array Std.U8 100#usize) :
    let a := (((((((((((((((((((out.set 72#usize 0#u8).set 73#usize 0#u8).set 74#usize 0#u8).set
      75#usize 0#u8).set 76#usize 0#u8).set 77#usize 0#u8).set 78#usize 0#u8).set
      79#usize 0#u8).set 80#usize 0#u8).set 81#usize 0#u8).set 82#usize 0#u8).set
      83#usize 0#u8).set 84#usize 0#u8).set 85#usize 0#u8).set 86#usize 0#u8).set
      87#usize 0#u8).set 88#usize 0#u8).set 89#usize 0#u8).set 90#usize 0#u8).set 91#usize 0#u8
    (∀ (j : Nat) (hj : 72 ≤ j ∧ j < 92), (a.val[j]'(by rw [arr100_len]; omega)) = 0#u8) ∧
    (∀ (j : Nat) (hj : j < 72), (a.val[j]'(by rw [arr100_len]; omega)) = (out.val[j]'(by rw [arr100_len]; omega))) := by
  intro a
  constructor
  · intro j hj
    have hcases : j = 72 ∨ j = 73 ∨ j = 74 ∨ j = 75 ∨ j = 76 ∨ j = 77 ∨ j = 78 ∨ j = 79 ∨
                  j = 80 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84 ∨ j = 85 ∨ j = 86 ∨ j = 87 ∨
                  j = 88 ∨ j = 89 ∨ j = 90 ∨ j = 91 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp only [a]; simp only [arr100_get_set]; norm_num)
  · intro j hj
    dsimp only [a]
    simp only [arr100_get_set]
    have hne : ∀ (k : Std.Usize), 72 ≤ k.val → j ≠ k.val := fun k hk => by omega
    simp only [hne 91#usize (by scalar_tac), hne 90#usize (by scalar_tac), hne 89#usize (by scalar_tac),
               hne 88#usize (by scalar_tac), hne 87#usize (by scalar_tac), hne 86#usize (by scalar_tac),
               hne 85#usize (by scalar_tac), hne 84#usize (by scalar_tac), hne 83#usize (by scalar_tac),
               hne 82#usize (by scalar_tac), hne 81#usize (by scalar_tac), hne 80#usize (by scalar_tac),
               hne 79#usize (by scalar_tac), hne 78#usize (by scalar_tac), hne 77#usize (by scalar_tac),
               hne 76#usize (by scalar_tac), hne 75#usize (by scalar_tac), hne 74#usize (by scalar_tac),
               hne 73#usize (by scalar_tac), hne 72#usize (by scalar_tac), ↓reduceIte]

set_option maxHeartbeats 1200000 in
/-- Encoding a valid `DatabaseHeader` produces the exact canonical 100-byte SQLite3 layout. -/
private theorem encode_header_produces_bytes (hdr : DatabaseHeader) (out : Array Std.U8 100#usize)
    (hvalid : ValidHeader hdr) :
    encode_header hdr out ⦃ r out' =>
      r = core.result.Result.Ok () ∧ EncodedHeaderBytes hdr out' ⦄ := by
  unfold encode_header
  step*
  have hps_raw : (if hdr.page_size = 65536#u32 then ok 1#u16 else ok (UScalar.cast .U16 hdr.page_size)) =
      ok (if hdr.page_size = 65536#u32 then 1#u16 else UScalar.cast .U16 hdr.page_size) := by
    split_ifs <;> rfl
  have hps_raw_val : (if hdr.page_size = 65536#u32 then 1#u16 else UScalar.cast .U16 hdr.page_size).val =
      if hdr.page_size.val = 65536 then 1 else hdr.page_size.val := by
    have hvp := hvalid.1; unfold ValidPageSize at hvp
    by_cases h64 : hdr.page_size = 65536#u32
    · have h64v : hdr.page_size.val = 65536 := congrArg UScalar.val h64
      simp only [h64, ↓reduceIte]; rfl
    · have h64v : hdr.page_size.val ≠ 65536 := fun h => h64 (UScalar.eq_of_val_eq h)
      simp only [h64, h64v, ↓reduceIte, u32_cast_u16_val]; omega
  rw [hps_raw]
  step*
  have hout16_eq : out16 =
      (((((((((((((((out.set 0#usize 83#u8).set 1#usize 81#u8).set 2#usize 76#u8).set
      3#usize 105#u8).set 4#usize 116#u8).set 5#usize 101#u8).set 6#usize 32#u8).set
      7#usize 102#u8).set 8#usize 111#u8).set 9#usize 114#u8).set 10#usize 109#u8).set
      11#usize 97#u8).set 12#usize 116#u8).set 13#usize 32#u8).set 14#usize 51#u8).set 15#usize 0#u8 := by
    rw [out16_post, out15_post, out14_post, out13_post, out12_post, out11_post, out10_post,
        out9_post, out8_post, out7_post, out6_post, out5_post, out4_post, out3_post, out2_post, out1_post]
  have hout23_eq : out23 =
      (((((out17.set 18#usize hdr.write_version).set 19#usize hdr.read_version).set
      20#usize hdr.reserved_space).set 21#usize 64#u8).set 22#usize 32#u8).set 23#usize 32#u8 := by
    rw [out23_post, out22_post, out21_post, out20_post, out19_post, out18_post]
  have hout55_eq : out55 =
      (((((((((((((((((((out35.set 72#usize 0#u8).set 73#usize 0#u8).set 74#usize 0#u8).set
      75#usize 0#u8).set 76#usize 0#u8).set 77#usize 0#u8).set 78#usize 0#u8).set
      79#usize 0#u8).set 80#usize 0#u8).set 81#usize 0#u8).set 82#usize 0#u8).set
      83#usize 0#u8).set 84#usize 0#u8).set 85#usize 0#u8).set 86#usize 0#u8).set
      87#usize 0#u8).set 88#usize 0#u8).set 89#usize 0#u8).set 90#usize 0#u8).set 91#usize 0#u8 := by
    rw [out55_post, out54_post, out53_post, out52_post, out51_post, out50_post, out49_post,
        out48_post, out47_post, out46_post, out45_post, out44_post, out43_post, out42_post,
        out41_post, out40_post, out39_post, out38_post, out37_post, out36_post]
  have hmagic := arr100_magic_bytes out
  rw [← hout16_eq] at hmagic
  rcases hmagic with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15⟩
  have hmeta := arr100_meta_bytes out17 hdr.write_version hdr.read_version hdr.reserved_space
  rw [← hout23_eq] at hmeta
  rcases hmeta with ⟨hwv, hrv, hrs, hf1, hf2, hf3, hmeta_pres⟩
  have hres := arr100_reserved_bytes out35
  rw [← hout55_eq] at hres
  rcases hres with ⟨hres_zero, hres_pres⟩
  have hback_92 : ∀ (j : Nat) (hj : j < 92),
      (out57.val[j]'(by rw [arr100_len]; omega)) = (out55.val[j]'(by rw [arr100_len]; omega)) := by
    intro j hj
    rw [arr100_pres_u32 _ _ 96 out57_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 92 out56_post4 j (by omega) (by omega)]
  have hback_72 : ∀ (j : Nat) (hj : j < 72),
      (out57.val[j]'(by rw [arr100_len]; omega)) = (out35.val[j]'(by rw [arr100_len]; omega)) := by
    intro j hj
    rw [hback_92 j (by omega), hres_pres j hj]
  have hback_24 : ∀ (j : Nat) (hj : j < 24),
      (out57.val[j]'(by rw [arr100_len]; omega)) = (out23.val[j]'(by rw [arr100_len]; omega)) := by
    intro j hj
    rw [hback_72 j (by omega)]
    rw [arr100_pres_u32 _ _ 68 out35_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 64 out34_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 60 out33_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 56 out32_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 52 out31_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 48 out30_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 44 out29_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 40 out28_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 36 out27_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 32 out26_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 28 out25_post4 j (by omega) (by omega)]
    rw [arr100_pres_u32 _ _ 24 out24_post4 j (by omega) (by omega)]
  have hback_18 : ∀ (j : Nat) (hj : j < 18),
      (out57.val[j]'(by rw [arr100_len]; omega)) = (out17.val[j]'(by rw [arr100_len]; omega)) := by
    intro j hj
    rw [hback_24 j (by omega), hmeta_pres j hj]
  have hback_16 : ∀ (j : Nat) (hj : j < 16),
      (out57.val[j]'(by rw [arr100_len]; omega)) = (out16.val[j]'(by rw [arr100_len]; omega)) := by
    intro j hj
    rw [hback_18 j (by omega)]
    exact out17_post2 j (by omega) (by omega) (by omega)
  have lift35 : ∀ (off : Nat) (v : Std.U32) (hoff : off + 3 < 72),
      HasU32BE out35.val off v (by rw [arr100_len]; omega) →
      HasU32BE out57.val off v (by rw [arr100_len]; omega) := fun off v hoff h =>
    hasU32BE_of_eq out35 out57 off v (by omega) (fun j _ hj2 => hback_72 j (by omega)) h
  unfold EncodedHeaderBytes
  refine ⟨by rw [hback_16 0 (by omega)]; exact hm0,
          by rw [hback_16 1 (by omega)]; exact hm1,
          by rw [hback_16 2 (by omega)]; exact hm2,
          by rw [hback_16 3 (by omega)]; exact hm3,
          by rw [hback_16 4 (by omega)]; exact hm4,
          by rw [hback_16 5 (by omega)]; exact hm5,
          by rw [hback_16 6 (by omega)]; exact hm6,
          by rw [hback_16 7 (by omega)]; exact hm7,
          by rw [hback_16 8 (by omega)]; exact hm8,
          by rw [hback_16 9 (by omega)]; exact hm9,
          by rw [hback_16 10 (by omega)]; exact hm10,
          by rw [hback_16 11 (by omega)]; exact hm11,
          by rw [hback_16 12 (by omega)]; exact hm12,
          by rw [hback_16 13 (by omega)]; exact hm13,
          by rw [hback_16 14 (by omega)]; exact hm14,
          by rw [hback_16 15 (by omega)]; exact hm15,
          ⟨by rw [hback_18 16 (by omega), out17_post, hps_raw_val],
           by rw [hback_18 17 (by omega), out17_post1, hps_raw_val]⟩,
          by rw [hback_24 18 (by omega)]; exact hwv,
          by rw [hback_24 19 (by omega)]; exact hrv,
          by rw [hback_24 20 (by omega)]; exact hrs,
          by rw [hback_24 21 (by omega)]; exact hf1,
          by rw [hback_24 22 (by omega)]; exact hf2,
          by rw [hback_24 23 (by omega)]; exact hf3,
          lift35 24 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            apply hasU32BE_pres_u32 _ _ _ 44 _ (by omega) (by omega) out29_post4
            apply hasU32BE_pres_u32 _ _ _ 40 _ (by omega) (by omega) out28_post4
            apply hasU32BE_pres_u32 _ _ _ 36 _ (by omega) (by omega) out27_post4
            apply hasU32BE_pres_u32 _ _ _ 32 _ (by omega) (by omega) out26_post4
            apply hasU32BE_pres_u32 _ _ _ 28 _ (by omega) (by omega) out25_post4
            exact ⟨out24_post, out24_post1, out24_post2, out24_post3⟩),
          lift35 28 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            apply hasU32BE_pres_u32 _ _ _ 44 _ (by omega) (by omega) out29_post4
            apply hasU32BE_pres_u32 _ _ _ 40 _ (by omega) (by omega) out28_post4
            apply hasU32BE_pres_u32 _ _ _ 36 _ (by omega) (by omega) out27_post4
            apply hasU32BE_pres_u32 _ _ _ 32 _ (by omega) (by omega) out26_post4
            exact ⟨out25_post, out25_post1, out25_post2, out25_post3⟩),
          lift35 32 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            apply hasU32BE_pres_u32 _ _ _ 44 _ (by omega) (by omega) out29_post4
            apply hasU32BE_pres_u32 _ _ _ 40 _ (by omega) (by omega) out28_post4
            apply hasU32BE_pres_u32 _ _ _ 36 _ (by omega) (by omega) out27_post4
            exact ⟨out26_post, out26_post1, out26_post2, out26_post3⟩),
          lift35 36 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            apply hasU32BE_pres_u32 _ _ _ 44 _ (by omega) (by omega) out29_post4
            apply hasU32BE_pres_u32 _ _ _ 40 _ (by omega) (by omega) out28_post4
            exact ⟨out27_post, out27_post1, out27_post2, out27_post3⟩),
          lift35 40 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            apply hasU32BE_pres_u32 _ _ _ 44 _ (by omega) (by omega) out29_post4
            exact ⟨out28_post, out28_post1, out28_post2, out28_post3⟩),
          lift35 44 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            apply hasU32BE_pres_u32 _ _ _ 48 _ (by omega) (by omega) out30_post4
            exact ⟨out29_post, out29_post1, out29_post2, out29_post3⟩),
          lift35 48 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            apply hasU32BE_pres_u32 _ _ _ 52 _ (by omega) (by omega) out31_post4
            exact ⟨out30_post, out30_post1, out30_post2, out30_post3⟩),
          lift35 52 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            apply hasU32BE_pres_u32 _ _ _ 56 _ (by omega) (by omega) out32_post4
            exact ⟨out31_post, out31_post1, out31_post2, out31_post3⟩),
          lift35 56 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            apply hasU32BE_pres_u32 _ _ _ 60 _ (by omega) (by omega) out33_post4
            exact ⟨out32_post, out32_post1, out32_post2, out32_post3⟩),
          lift35 60 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            apply hasU32BE_pres_u32 _ _ _ 64 _ (by omega) (by omega) out34_post4
            exact ⟨out33_post, out33_post1, out33_post2, out33_post3⟩),
          lift35 64 _ (by omega) (by
            apply hasU32BE_pres_u32 _ _ _ 68 _ (by omega) (by omega) out35_post4
            exact ⟨out34_post, out34_post1, out34_post2, out34_post3⟩),
          lift35 68 _ (by omega) ⟨out35_post, out35_post1, out35_post2, out35_post3⟩,
          by intro j hj; rw [hback_92 j (by omega)]; exact hres_zero j hj,
          hasU32BE_pres_u32 _ _ 92 96 _ (by omega) (by omega) out57_post4
            ⟨out56_post, out56_post1, out56_post2, out56_post3⟩,
          ⟨out57_post, out57_post1, out57_post2, out57_post3⟩⟩

/-- End-to-end Rust encode/decode round-trip theorem for the 100-byte SQLite3 database header:
    For EVERY valid `DatabaseHeader` and arbitrary 100-byte buffer `out`,
    `encode_header hdr out` succeeds with `Ok ()` and produces `out'` such that
    `decode_header (Array.to_slice out')` recovers the exact `hdr`. -/
theorem rust_header_roundtrip (hdr : DatabaseHeader) (out : Array Std.U8 100#usize)
    (hvalid : ValidHeader hdr) :
    encode_header hdr out ⦃ r out' =>
      r = core.result.Result.Ok () ∧
      decode_header (Array.to_slice out') ⦃ r2 => r2 = core.result.Result.Ok hdr ⦄ ⦄ := by
  exact Aeneas.Std.WP.spec_mono (encode_header_produces_bytes hdr out hvalid)
    (fun ⟨r, out'⟩ ⟨hr, henc⟩ => ⟨hr, decode_header_of_encoded hdr out' hvalid henc⟩)

/-! ### Explicit refinement theorems connecting Aeneas-generated Rust codecs to `Specs.Header` -/

private def hdrU8ToUInt8 (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

private theorem ui32_eq_iff (x : Std.U32) (c : UInt32) :
    (UInt32.ofBitVec x.bv == c) = true ↔ x.val = c.toNat := by
  rw [beq_iff_eq]
  constructor
  · intro h; exact congrArg UInt32.toNat h
  · intro h; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h

private theorem ui8_eq_iff (x : Std.U8) (c : UInt8) :
    (UInt8.ofBitVec x.bv == c) = true ↔ x.val = c.toNat := by
  rw [beq_iff_eq]
  constructor
  · intro h; exact congrArg UInt8.toNat h
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h

private theorem validPageSize_iff_spec (ps : Std.U32) :
    ValidPageSize ps.val ↔ isValidPageSize (UInt32.ofBitVec ps.bv) = true := by
  unfold ValidPageSize isValidPageSize
  simp only [Bool.or_eq_true, ui32_eq_iff]
  change (ps.val = 512 ∨ ps.val = 1024 ∨ ps.val = 2048 ∨ ps.val = 4096 ∨
          ps.val = 8192 ∨ ps.val = 16384 ∨ ps.val = 32768 ∨ ps.val = 65536) ↔
         (((((((ps.val = 512 ∨ ps.val = 1024) ∨ ps.val = 2048) ∨ ps.val = 4096) ∨
               ps.val = 8192) ∨ ps.val = 16384) ∨ ps.val = 32768) ∨ ps.val = 65536)
  omega

/-- Exact refinement of Aeneas-generated `is_valid_page_size` against `Specs.Header.isValidPageSize`. -/
theorem is_valid_page_size_refines_spec (ps : Std.U32) :
    is_valid_page_size ps ⦃ b => b = isValidPageSize (UInt32.ofBitVec ps.bv) ⦄ := by
  exact Aeneas.Std.WP.spec_mono (is_valid_page_size_spec ps) (fun b hb => by
    cases b <;> cases hs : isValidPageSize (UInt32.ofBitVec ps.bv)
    · rfl
    · exfalso; exact Bool.false_ne_true (hb.mpr ((validPageSize_iff_spec ps).mpr hs))
    · exfalso; exact Bool.false_ne_true (hs.symm.trans ((validPageSize_iff_spec ps).mp (hb.mp rfl)))
    · rfl)

/-- Equivalence between `ValidHeader` and human-owned `Specs.Header.isValidHeaderSpec`. -/
theorem validHeader_iff_spec (hdr : DatabaseHeader) :
    ValidHeader hdr ↔ isValidHeaderSpec (toHeaderSpec hdr) = true := by
  unfold ValidHeader isValidHeaderSpec toHeaderSpec minUsablePageSize
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
             ← validPageSize_iff_spec, ui32_eq_iff, ui8_eq_iff]
  have hwv : (UInt8.ofBitVec hdr.write_version.bv ≥ 1) ↔ (1 ≤ hdr.write_version.val) := by
    simp only [ge_iff_le, UInt8.le_iff_toNat_le, UInt8.toNat_ofBitVec]; rfl
  have hsf : (UInt32.ofBitVec hdr.schema_format.bv ≤ 4) ↔ (hdr.schema_format.val ≤ 4) := by
    simp only [UInt32.le_iff_toNat_le, UInt32.toNat_ofBitVec]; rfl
  have hlrb : (UInt32.ofBitVec hdr.largest_root_btree_page.bv ≠ 0) ↔ (hdr.largest_root_btree_page.val ≠ 0) := by
    constructor
    · intro h heq; apply h; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq
    · intro h heq; apply h; exact congrArg UInt32.toNat heq
  have husable : ValidPageSize hdr.page_size.val →
      ((UInt32.ofBitVec hdr.page_size.bv - (UInt8.ofBitVec hdr.reserved_space.bv).toUInt32 ≥ 480) ↔
       (hdr.page_size.val - hdr.reserved_space.val ≥ 480)) := by
    intro hvp
    unfold ValidPageSize at hvp
    have hres_lt : hdr.reserved_space.val < 256 := hdr.reserved_space.bv.isLt
    have hsub : (UInt32.ofBitVec hdr.page_size.bv - (UInt8.ofBitVec hdr.reserved_space.bv).toUInt32).toNat =
        hdr.page_size.val - hdr.reserved_space.val := by
      have hle : (UInt8.ofBitVec hdr.reserved_space.bv).toUInt32.toNat ≤ (UInt32.ofBitVec hdr.page_size.bv).toNat := by
        change hdr.reserved_space.val ≤ hdr.page_size.val
        omega
      rw [UInt32.toNat_sub_of_le _ _ hle]
      rfl
    simp only [ge_iff_le, UInt32.le_iff_toNat_le, hsub]
    rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, hwv.mpr h2⟩, h3⟩, (husable h1).mpr h4⟩, hsf.mpr h5⟩, ?_⟩, ?_⟩
    · rcases h6 with h | h | h | ⟨ha, hb⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨ha, hb⟩
    · rcases h7 with h | h
      · exact Or.inl (hlrb.mpr h)
      · exact Or.inr h
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, hwv.mp h2, h3, (husable h1).mp h4, hsf.mp h5, ?_, ?_⟩
    · rcases h6 with ((h | h) | h) | ⟨ha, hb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))
    · rcases h7 with h | h
      · exact Or.inl (hlrb.mp h)
      · exact Or.inr h

/-- Exact refinement of Aeneas-generated `is_valid_header` against `Specs.Header.isValidHeaderSpec`. -/
theorem is_valid_header_refines_spec (hdr : DatabaseHeader) :
    is_valid_header hdr ⦃ b => b = isValidHeaderSpec (toHeaderSpec hdr) ⦄ := by
  exact Aeneas.Std.WP.spec_mono (is_valid_header_spec hdr) (fun b hb => by
    cases b <;> cases hs : isValidHeaderSpec (toHeaderSpec hdr)
    · rfl
    · exfalso; exact Bool.false_ne_true (hb.mpr ((validHeader_iff_spec hdr).mpr hs))
    · exfalso; exact Bool.false_ne_true (hs.symm.trans ((validHeader_iff_spec hdr).mp (hb.mp rfl)))
    · rfl)

private theorem u8_eq_of_val_eq_nat (a : Std.U8) (b : UInt8) (h : a.val = b.toNat) :
    hdrU8ToUInt8 a = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact h

private theorem u32ToBeBytes_toNat (v : Std.U32) :
    let u := UInt32.ofBitVec v.bv
    (u >>> 24).toUInt8.toNat = v.val / 2^24 ∧
    ((u >>> 16) &&& 0xff).toUInt8.toNat = (v.val / 2^16) % 256 ∧
    ((u >>> 8) &&& 0xff).toUInt8.toNat = (v.val / 2^8) % 256 ∧
    (u &&& 0xff).toUInt8.toNat = v.val % 256 := by
  have hlt : v.val < 2^32 := v.bv.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((v.bv >>> 24).setWidth 8).toNat = v.bv.toNat / 2^24
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · change (((v.bv >>> 16) &&& 255#32).setWidth 8).toNat = (v.bv.toNat / 2^16) % 256
    rw [BitVec.toNat_setWidth, bv32_and_255_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · change (((v.bv >>> 8) &&& 255#32).setWidth 8).toNat = (v.bv.toNat / 2^8) % 256
    rw [BitVec.toNat_setWidth, bv32_and_255_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · change ((v.bv &&& 255#32).setWidth 8).toNat = v.bv.toNat % 256
    rw [BitVec.toNat_setWidth, bv32_and_255_toNat]
    omega

private theorem specEncodeHeaderBytes_len (h : HeaderSpec) :
    (specEncodeHeaderBytes h).length = 100 := by
  unfold specEncodeHeaderBytes sqliteHeaderMagicBytes u16ToBeBytes u32ToBeBytes
  simp

private theorem arr100_u32_eq_spec (arr : Array Std.U8 100#usize) (off : Nat) (v : Std.U32)
    (hoff : off + 3 < 100)
    (h : HasU32BE arr.val off v (by rw [arr100_len]; omega)) :
    ((arr.val.map hdrU8ToUInt8).drop off).take 4 = u32ToBeBytes (UInt32.ofBitVec v.bv) := by
  have hlen : (arr.val.map hdrU8ToUInt8).length = 100 := by rw [List.length_map, arr100_len]
  have hspec := u32ToBeBytes_toNat v
  rcases h with ⟨h0, h1, h2, h3⟩
  apply List.ext_getElem (by simp [List.length_take, List.length_drop, hlen, u32ToBeBytes]; omega)
  intro k hk1 hk2
  rw [List.getElem_take, List.getElem_drop, List.getElem_map]
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [u32ToBeBytes] at hk2; omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero, u32ToBeBytes, List.getElem_cons_zero]
    exact u8_eq_of_val_eq_nat _ _ (h0.trans hspec.1.symm)
  · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    exact u8_eq_of_val_eq_nat _ _ (h1.trans hspec.2.1.symm)
  · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    exact u8_eq_of_val_eq_nat _ _ (h2.trans hspec.2.2.1.symm)
  · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero]
    exact u8_eq_of_val_eq_nat _ _ (h3.trans hspec.2.2.2.symm)

private theorem list_eq_concat_segments (l : List UInt8) (hl : l.length = 100) :
    l =
      l.take 16 ++
      (l.drop 16).take 2 ++
      (l.drop 18).take 6 ++
      (l.drop 24).take 4 ++
      (l.drop 28).take 4 ++
      (l.drop 32).take 4 ++
      (l.drop 36).take 4 ++
      (l.drop 40).take 4 ++
      (l.drop 44).take 4 ++
      (l.drop 48).take 4 ++
      (l.drop 52).take 4 ++
      (l.drop 56).take 4 ++
      (l.drop 60).take 4 ++
      (l.drop 64).take 4 ++
      (l.drop 68).take 4 ++
      (l.drop 72).take 20 ++
      (l.drop 92).take 4 ++
      (l.drop 96).take 4 := by
  have split : ∀ (a b : Nat), a + b ≤ 100 →
      l.drop a = (l.drop a).take b ++ l.drop (a + b) := fun a b _ => by
    rw [← List.drop_drop, List.take_append_drop]
  have h0 : l = l.drop 0 := rfl
  have h100 : l.drop 100 = [] := List.drop_eq_nil_of_le (by omega)
  conv_lhs =>
    rw [h0, split 0 16 (by omega), split 16 2 (by omega), split 18 6 (by omega),
        split 24 4 (by omega), split 28 4 (by omega), split 32 4 (by omega),
        split 36 4 (by omega), split 40 4 (by omega), split 44 4 (by omega),
        split 48 4 (by omega), split 52 4 (by omega), split 56 4 (by omega),
        split 60 4 (by omega), split 64 4 (by omega), split 68 4 (by omega),
        split 72 20 (by omega), split 92 4 (by omega), split 96 4 (by omega), h100]
  simp [List.append_assoc]

set_option maxHeartbeats 800000 in
private theorem encodedHeaderBytes_eq_spec (hdr : DatabaseHeader) (arr : Array Std.U8 100#usize)
    (hvalid : ValidHeader hdr) (henc : EncodedHeaderBytes hdr arr) :
    arr.val.map hdrU8ToUInt8 = specEncodeHeaderBytes (toHeaderSpec hdr) := by
  let l := arr.val.map hdrU8ToUInt8
  have hlen : l.length = 100 := by rw [List.length_map, arr100_len]
  rcases henc with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
    ⟨hps0, hps1⟩, hwv, hrv, hres, hf1, hf2, hf3,
    hfcc, hds, hfl, htfl, hsc, hsf, hdpc, hlrb, hte, huv, hiv, haid, hzeros, hvvf, hsver⟩
  have hmagic : l.take 16 = sqliteHeaderMagicBytes := by
    apply List.ext_getElem (by simp [List.length_take, hlen, sqliteHeaderMagicBytes])
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_map]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                  k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
      simp [sqliteHeaderMagicBytes] at hk2; omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [sqliteHeaderMagicBytes, hdrU8ToUInt8, *]
  have hps_raw :
      let psRaw : UInt16 := if (toHeaderSpec hdr).pageSize == 65536 then 1 else (toHeaderSpec hdr).pageSize.toUInt16
      (l.drop 16).take 2 = u16ToBeBytes psRaw := by
    intro psRaw
    have hvp := hvalid.1; unfold ValidPageSize at hvp
    have hps_pair : (psRaw >>> 8).toUInt8.toNat = (if hdr.page_size.val = 65536 then 1 else hdr.page_size.val) / 256 ∧
        (psRaw &&& 0xff).toUInt8.toNat = (if hdr.page_size.val = 65536 then 1 else hdr.page_size.val) % 256 := by
      by_cases h64 : hdr.page_size.val = 65536
      · have h64' : ((toHeaderSpec hdr).pageSize == 65536) = true := (ui32_eq_iff hdr.page_size 65536).2 h64
        dsimp only [psRaw]; simp only [h64, h64', ↓reduceIte]; decide
      · have h64' : ¬((toHeaderSpec hdr).pageSize == 65536) = true := by rw [toHeaderSpec, ui32_eq_iff]; exact h64
        have h64f : ((toHeaderSpec hdr).pageSize == 65536) = false := Bool.eq_false_iff.mpr h64'
        dsimp only [psRaw]; simp only [h64, h64f, Bool.false_eq_true, ↓reduceIte]
        have hlt : hdr.page_size.val < 65536 := by omega
        constructor
        · change (((hdr.page_size.bv.setWidth 16) >>> 8).setWidth 8).toNat = hdr.page_size.val / 256
          rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
          have : hdr.page_size.bv.toNat = hdr.page_size.val := rfl
          omega
        · change (((hdr.page_size.bv.setWidth 16) &&& 255#16).setWidth 8).toNat = hdr.page_size.val % 256
          rw [BitVec.toNat_setWidth, bv16_and_255_toNat, BitVec.toNat_setWidth]
          have : hdr.page_size.bv.toNat = hdr.page_size.val := rfl
          omega
    apply List.ext_getElem (by simp [List.length_take, List.length_drop, hlen, u16ToBeBytes])
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map]
    have hk2' : k = 0 ∨ k = 1 := by simp [u16ToBeBytes] at hk2; omega
    rcases hk2' with rfl | rfl
    · simp only [Nat.add_zero, u16ToBeBytes, List.getElem_cons_zero]
      exact u8_eq_of_val_eq_nat _ _ (hps0.trans hps_pair.1.symm)
    · simp only [u16ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero]
      exact u8_eq_of_val_eq_nat _ _ (hps1.trans hps_pair.2.symm)
  have hmeta : (l.drop 18).take 6 =
      [(toHeaderSpec hdr).writeVersion, (toHeaderSpec hdr).readVersion,
       (toHeaderSpec hdr).reservedSpace, 64, 32, 32] := by
    apply List.ext_getElem (by simp [List.length_take, List.length_drop, hlen])
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map]
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk2; omega
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [toHeaderSpec, hdrU8ToUInt8, *]
  have hres_z : (l.drop 72).take 20 = List.replicate 20 (0 : UInt8) := by
    apply List.ext_getElem (by simp [List.length_take, List.length_drop, hlen])
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_replicate]
    rw [hzeros (72 + k) ⟨by omega, by simp at hk2; omega⟩]
    rfl
  change l = specEncodeHeaderBytes (toHeaderSpec hdr)
  rw [list_eq_concat_segments l hlen, hmagic, hps_raw, hmeta, hres_z,
      arr100_u32_eq_spec arr 24 _ (by omega) hfcc,
      arr100_u32_eq_spec arr 28 _ (by omega) hds,
      arr100_u32_eq_spec arr 32 _ (by omega) hfl,
      arr100_u32_eq_spec arr 36 _ (by omega) htfl,
      arr100_u32_eq_spec arr 40 _ (by omega) hsc,
      arr100_u32_eq_spec arr 44 _ (by omega) hsf,
      arr100_u32_eq_spec arr 48 _ (by omega) hdpc,
      arr100_u32_eq_spec arr 52 _ (by omega) hlrb,
      arr100_u32_eq_spec arr 56 _ (by omega) hte,
      arr100_u32_eq_spec arr 60 _ (by omega) huv,
      arr100_u32_eq_spec arr 64 _ (by omega) hiv,
      arr100_u32_eq_spec arr 68 _ (by omega) haid,
      arr100_u32_eq_spec arr 92 _ (by omega) hvvf,
      arr100_u32_eq_spec arr 96 _ (by omega) hsver]
  rfl

/-- Exact canonical refinement of Aeneas-generated `encode_header` against
    human-owned `VSqlite.Specs.isValidHeaderSpec` and `VSqlite.Specs.specEncodeHeaderBytes`. -/
theorem encode_header_refines_spec (hdr : DatabaseHeader) (out : Array Std.U8 100#usize) :
    encode_header hdr out ⦃ r out' =>
      if isValidHeaderSpec (toHeaderSpec hdr) then
        r = core.result.Result.Ok () ∧
        out'.val.map hdrU8ToUInt8 = specEncodeHeaderBytes (toHeaderSpec hdr)
      else
        r = core.result.Result.Err Error.InvalidHeader ⦄ := by
  by_cases hv : isValidHeaderSpec (toHeaderSpec hdr) = true
  · simp only [hv, ↓reduceIte]
    have hvalid : ValidHeader hdr := (validHeader_iff_spec hdr).mpr hv
    exact Aeneas.Std.WP.spec_mono (encode_header_produces_bytes hdr out hvalid)
      (fun ⟨r, out'⟩ ⟨hr, henc⟩ => ⟨hr, encodedHeaderBytes_eq_spec hdr out' hvalid henc⟩)
  · simp only [hv]
    have hnot : ¬ValidHeader hdr := fun h => hv ((validHeader_iff_spec hdr).mp h)
    unfold encode_header
    step*

private theorem magic_take16_iff (input : Slice Std.U8) (h : 16 ≤ input.val.length) :
    ((input.val.map hdrU8ToUInt8).take 16 == sqliteHeaderMagicBytes) = true ↔
      ((input.val[0]'(by omega)) = 83#u8 ∧ (input.val[1]'(by omega)) = 81#u8 ∧
       (input.val[2]'(by omega)) = 76#u8 ∧ (input.val[3]'(by omega)) = 105#u8 ∧
       (input.val[4]'(by omega)) = 116#u8 ∧ (input.val[5]'(by omega)) = 101#u8 ∧
       (input.val[6]'(by omega)) = 32#u8 ∧ (input.val[7]'(by omega)) = 102#u8 ∧
       (input.val[8]'(by omega)) = 111#u8 ∧ (input.val[9]'(by omega)) = 114#u8 ∧
       (input.val[10]'(by omega)) = 109#u8 ∧ (input.val[11]'(by omega)) = 97#u8 ∧
       (input.val[12]'(by omega)) = 116#u8 ∧ (input.val[13]'(by omega)) = 32#u8 ∧
       (input.val[14]'(by omega)) = 51#u8 ∧ (input.val[15]'(by omega)) = 0#u8) := by
  have htake_len : ((input.val.map hdrU8ToUInt8).take 16).length = 16 := by simp [List.length_take]; omega
  rw [beq_iff_eq]
  constructor
  · intro heq
    have hidx : ∀ (k : Nat) (hk : k < 16),
        (input.val[k]'(by omega)).val = (sqliteHeaderMagicBytes[k]'hk).toNat := by
      intro k hk
      have hget := congrArg (fun l => l[k]?) heq
      have h1 : ((input.val.map hdrU8ToUInt8).take 16)[k]? = some (hdrU8ToUInt8 (input.val[k]'(by omega))) := by
        rw [List.getElem?_take_of_lt hk, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
        rfl
      have h2 : sqliteHeaderMagicBytes[k]? = some (sqliteHeaderMagicBytes[k]'hk) :=
        List.getElem?_eq_getElem hk
      rw [h1, h2, Option.some.injEq] at hget
      exact congrArg UInt8.toNat hget
    exact ⟨UScalar.eq_of_val_eq (hidx 0 (by decide)), UScalar.eq_of_val_eq (hidx 1 (by decide)),
           UScalar.eq_of_val_eq (hidx 2 (by decide)), UScalar.eq_of_val_eq (hidx 3 (by decide)),
           UScalar.eq_of_val_eq (hidx 4 (by decide)), UScalar.eq_of_val_eq (hidx 5 (by decide)),
           UScalar.eq_of_val_eq (hidx 6 (by decide)), UScalar.eq_of_val_eq (hidx 7 (by decide)),
           UScalar.eq_of_val_eq (hidx 8 (by decide)), UScalar.eq_of_val_eq (hidx 9 (by decide)),
           UScalar.eq_of_val_eq (hidx 10 (by decide)), UScalar.eq_of_val_eq (hidx 11 (by decide)),
           UScalar.eq_of_val_eq (hidx 12 (by decide)), UScalar.eq_of_val_eq (hidx 13 (by decide)),
           UScalar.eq_of_val_eq (hidx 14 (by decide)), UScalar.eq_of_val_eq (hidx 15 (by decide))⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    apply List.ext_getElem (by rw [htake_len]; rfl)
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_map]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                  k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [sqliteHeaderMagicBytes, hdrU8ToUInt8, *]

private theorem reserved_zeroes_iff (input : Slice Std.U8) (h : 92 ≤ input.val.length) :
    (((input.val.map hdrU8ToUInt8).drop 72).take 20 == List.replicate 20 (0 : UInt8)) = true ↔
      (∀ (j : Nat) (hj : 72 ≤ j ∧ j < 92), (input.val[j]'(by omega)) = 0#u8) := by
  have htake_len : (((input.val.map hdrU8ToUInt8).drop 72).take 20).length = 20 := by
    simp [List.length_take, List.length_drop]; omega
  rw [beq_iff_eq]
  constructor
  · intro heq j hj
    have hk : j - 72 < 20 := by omega
    have hj_eq : 72 + (j - 72) = j := by omega
    have hget := congrArg (fun l => l[j - 72]?) heq
    have h1 : (((input.val.map hdrU8ToUInt8).drop 72).take 20)[j - 72]? =
        some (hdrU8ToUInt8 (input.val[j]'(by omega))) := by
      rw [List.getElem?_take_of_lt hk, List.getElem?_drop, hj_eq, List.getElem?_map,
          List.getElem?_eq_getElem (by omega)]
      rfl
    have h2 : (List.replicate 20 (0 : UInt8))[j - 72]? = some (0 : UInt8) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hk), List.getElem_replicate]
    rw [h1, h2, Option.some.injEq] at hget
    apply UScalar.eq_of_val_eq
    exact congrArg UInt8.toNat hget
  · intro hz
    apply List.ext_getElem (by rw [htake_len, List.length_replicate])
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_replicate]
    have hzk := hz (72 + k) ⟨by omega, by omega⟩
    rw [hzk]
    rfl

private theorem getD_map_eq (input : Slice Std.U8) (k : Nat) (hk : k < input.val.length) :
    (input.val.map hdrU8ToUInt8).getD k 0 = hdrU8ToUInt8 (input.val[k]'hk) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

private theorem readU16BeSpec_eq (input : Slice Std.U8) (off : Nat) (r : Std.U16)
    (hoff : off + 1 < input.val.length)
    (hr : r.val = (input.val[off]'(by omega)).val * 256 + (input.val[off + 1]'(by omega)).val) :
    UInt16.ofBitVec r.bv = readU16BeSpec (input.val.map hdrU8ToUInt8) off := by
  unfold readU16BeSpec
  rw [getD_map_eq input off (by omega), getD_map_eq input (off + 1) (by omega)]
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change r.val = _
  rw [hr]
  have ha : ((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt16.toBitVec).toNat < 256 := by
    change ((input.val[off]'(by omega)).bv.setWidth 16).toNat < 256
    rw [BitVec.toNat_setWidth]
    have := (input.val[off]'(by omega)).bv.isLt
    omega
  have hb : ((hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt16.toBitVec).toNat < 256 := by
    change ((input.val[off + 1]'(by omega)).bv.setWidth 16).toNat < 256
    rw [BitVec.toNat_setWidth]
    have := (input.val[off + 1]'(by omega)).bv.isLt
    omega
  have hpack := bv16_shl8_or_toNat
    (hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt16.toBitVec
    (hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt16.toBitVec ha hb
  have heq_bv : (((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt16 <<< 8) |||
      (hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt16).toBitVec =
      ((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt16.toBitVec <<< 8) |||
      (hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt16.toBitVec := rfl
  rw [heq_bv, hpack]
  have ha_val : ((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt16.toBitVec).toNat = (input.val[off]'(by omega)).val := by
    change ((input.val[off]'(by omega)).bv.setWidth 16).toNat = (input.val[off]'(by omega)).bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans (input.val[off]'(by omega)).bv.isLt (by decide))
  have hb_val : ((hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt16.toBitVec).toNat = (input.val[off + 1]'(by omega)).val := by
    change ((input.val[off + 1]'(by omega)).bv.setWidth 16).toNat = (input.val[off + 1]'(by omega)).bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans (input.val[off + 1]'(by omega)).bv.isLt (by decide))
  rw [ha_val, hb_val]

private theorem readU32BeSpec_eq (input : Slice Std.U8) (off : Nat) (r : Std.U32)
    (hoff : off + 3 < input.val.length)
    (hr : r.val = (((input.val[off]'(by omega)).val * 256 +
                    (input.val[off + 1]'(by omega)).val) * 256 +
                    (input.val[off + 2]'(by omega)).val) * 256 +
                    (input.val[off + 3]'(by omega)).val) :
    UInt32.ofBitVec r.bv = readU32BeSpec (input.val.map hdrU8ToUInt8) off := by
  unfold readU32BeSpec
  rw [getD_map_eq input off (by omega), getD_map_eq input (off + 1) (by omega),
      getD_map_eq input (off + 2) (by omega), getD_map_eq input (off + 3) (by omega)]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change r.val = _
  rw [hr]
  have hval : ∀ (k : Nat) (hk : k < input.val.length),
      ((hdrU8ToUInt8 (input.val[k]'hk)).toUInt32.toBitVec).toNat = (input.val[k]'hk).val := fun k hk => by
    change ((input.val[k]'hk).bv.setWidth 32).toNat = (input.val[k]'hk).bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans (input.val[k]'hk).bv.isLt (by decide))
  have hlt : ∀ (k : Nat) (hk : k < input.val.length),
      ((hdrU8ToUInt8 (input.val[k]'hk)).toUInt32.toBitVec).toNat < 256 := fun k hk => by
    rw [hval k hk]; exact (input.val[k]'hk).bv.isLt
  have hpack := bv32_pack4_toNat
    (hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt32.toBitVec
    (hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt32.toBitVec
    (hdrU8ToUInt8 (input.val[off + 2]'(by omega))).toUInt32.toBitVec
    (hdrU8ToUInt8 (input.val[off + 3]'(by omega))).toUInt32.toBitVec
    (hlt off (by omega)) (hlt (off + 1) (by omega)) (hlt (off + 2) (by omega)) (hlt (off + 3) (by omega))
  have heq_bv :
      (((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt32 <<< 24) |||
       ((hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt32 <<< 16) |||
       ((hdrU8ToUInt8 (input.val[off + 2]'(by omega))).toUInt32 <<< 8) |||
       (hdrU8ToUInt8 (input.val[off + 3]'(by omega))).toUInt32).toBitVec =
      ((((hdrU8ToUInt8 (input.val[off]'(by omega))).toUInt32.toBitVec <<< 24) |||
        ((hdrU8ToUInt8 (input.val[off + 1]'(by omega))).toUInt32.toBitVec <<< 16)) |||
       ((hdrU8ToUInt8 (input.val[off + 2]'(by omega))).toUInt32.toBitVec <<< 8)) |||
      (hdrU8ToUInt8 (input.val[off + 3]'(by omega))).toUInt32.toBitVec := rfl
  rw [heq_bv, hpack, hval off (by omega), hval (off + 1) (by omega), hval (off + 2) (by omega), hval (off + 3) (by omega)]

private theorem u8_bne_true_of_ne (x c : Std.U8) (h : x ≠ c) :
    (hdrU8ToUInt8 x != UInt8.ofBitVec c.bv) = true := by
  rw [bne_iff_ne]
  intro heq
  apply h
  apply UScalar.eq_of_val_eq
  exact congrArg UInt8.toNat heq

set_option maxHeartbeats 1200000 in
/-- Exact semantic refinement of Aeneas-generated `decode_header` against
    human-owned `VSqlite.Specs.specDecodeHeader` on EVERY `&[u8]` slice:
    - Returns `Err UnexpectedEof` iff `specDecodeHeader` returns `.error .unexpectedEof`
    - Returns `Err InvalidHeader` iff `specDecodeHeader` returns `.error .invalidHeader`
    - Returns `Ok hdr` iff `specDecodeHeader` returns `.ok (toHeaderSpec hdr)` with `isValidHeaderSpec`. -/
theorem decode_header_refines_spec (input : Slice Std.U8) :
    decode_header input ⦃ r =>
      match specDecodeHeader (input.val.map hdrU8ToUInt8) with
      | .error .unexpectedEof => r = core.result.Result.Err Error.UnexpectedEof
      | .error .invalidHeader => r = core.result.Result.Err Error.InvalidHeader
      | .ok h => ∃ hdr, r = core.result.Result.Ok hdr ∧ toHeaderSpec hdr = h ∧ isValidHeaderSpec h = true ⦄ := by
  let bs := input.val.map hdrU8ToUInt8
  have hlen_bs : bs.length = input.val.length := List.length_map _
  change decode_header input ⦃ r =>
    match specDecodeHeader bs with
    | .error .unexpectedEof => r = core.result.Result.Err Error.UnexpectedEof
    | .error .invalidHeader => r = core.result.Result.Err Error.InvalidHeader
    | .ok h => ∃ hdr, r = core.result.Result.Ok hdr ∧ toHeaderSpec hdr = h ∧ isValidHeaderSpec h = true ⦄
  unfold decode_header SQLITE_HEADER_SIZE
  step*
  · -- input.length < 100
    have hlt : bs.length < sqliteHeaderSize := by unfold sqliteHeaderSize; scalar_tac
    unfold specDecodeHeader; simp only [hlt, ↓reduceIte]
  · -- magic ok
    have hlen100 : 100 ≤ input.val.length := by scalar_tac
    have hge : ¬(bs.length < sqliteHeaderSize) := by unfold sqliteHeaderSize; omega
    have hmagic : (bs.take 16 == sqliteHeaderMagicBytes) = true :=
      (magic_take16_iff input (by omega)).mpr (b_post.mp ‹b = true›)
    have hmagic_bne : (bs.take 16 != sqliteHeaderMagicBytes) = false := by simp [bne, hmagic]
    have hps_spec : UInt16.ofBitVec page_size_raw.bv = readU16BeSpec bs 16 :=
      readU16BeSpec_eq input 16 page_size_raw (by omega) page_size_raw_post
    have hps_branch :
        ∀ (ps : Std.U32),
          (UInt32.ofBitVec ps.bv = if readU16BeSpec bs 16 == 1 then 65536 else (readU16BeSpec bs 16).toUInt32) →
          (do
            let write_version ← input.index_usize 18#usize
            let read_version ← input.index_usize 19#usize
            let reserved_space ← input.index_usize 20#usize
            let max_payload_fraction ← input.index_usize 21#usize
            let min_payload_fraction ← input.index_usize 22#usize
            let leaf_payload_fraction ← input.index_usize 23#usize
            if max_payload_fraction != 64#u8 then ok (core.result.Result.Err Error.InvalidHeader)
            else if min_payload_fraction != 32#u8 then ok (core.result.Result.Err Error.InvalidHeader)
            else if leaf_payload_fraction != 32#u8 then ok (core.result.Result.Err Error.InvalidHeader)
            else
              let b1 ← check_reserved_zeroes input
              if b1 then
                let i1 ← read_u32_be input 24#usize
                let i2 ← read_u32_be input 28#usize
                let i3 ← read_u32_be input 32#usize
                let i4 ← read_u32_be input 36#usize
                let i5 ← read_u32_be input 40#usize
                let i6 ← read_u32_be input 44#usize
                let i7 ← read_u32_be input 48#usize
                let i8 ← read_u32_be input 52#usize
                let i9 ← read_u32_be input 56#usize
                let i10 ← read_u32_be input 60#usize
                let i11 ← read_u32_be input 64#usize
                let i12 ← read_u32_be input 68#usize
                let i13 ← read_u32_be input 92#usize
                let i14 ← read_u32_be input 96#usize
                let header : DatabaseHeader :=
                  { page_size := ps, write_version := write_version, read_version := read_version,
                    reserved_space := reserved_space, file_change_counter := i1, database_size_pages := i2,
                    first_freelist_trunk_page := i3, total_freelist_pages := i4, schema_cookie := i5,
                    schema_format := i6, default_page_cache_size := i7, largest_root_btree_page := i8,
                    text_encoding := i9, user_version := i10, incremental_vacuum_mode := i11,
                    application_id := i12, version_valid_for := i13, sqlite_version_number := i14 }
                let b2 ← is_valid_header header
                if b2 then ok (core.result.Result.Ok header)
                else ok (core.result.Result.Err Error.InvalidHeader)
              else ok (core.result.Result.Err Error.InvalidHeader))
          ⦃ r =>
            match specDecodeHeader bs with
            | .error .unexpectedEof => r = core.result.Result.Err Error.UnexpectedEof
            | .error .invalidHeader => r = core.result.Result.Err Error.InvalidHeader
            | .ok h => ∃ hdr, r = core.result.Result.Ok hdr ∧ toHeaderSpec hdr = h ∧ isValidHeaderSpec h = true ⦄ := by
      intro ps hps_eq
      step*
      · -- max_payload_fraction != 64
        have hne : max_payload_fraction ≠ 64#u8 := bne_iff_ne.mp ‹(max_payload_fraction != 64#u8) = true›
        have hf : (bs.getD 21 0 != 64) = true := by
          rw [getD_map_eq input 21 (by omega), ← max_payload_fraction_post]
          exact u8_bne_true_of_ne max_payload_fraction 64#u8 hne
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      · -- min_payload_fraction != 32
        have hne : min_payload_fraction ≠ 32#u8 := bne_iff_ne.mp ‹(min_payload_fraction != 32#u8) = true›
        have hf : (bs.getD 22 0 != 32) = true := by
          rw [getD_map_eq input 22 (by omega), ← min_payload_fraction_post]
          exact u8_bne_true_of_ne min_payload_fraction 32#u8 hne
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf, Bool.true_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      · -- leaf_payload_fraction != 32
        have hne : leaf_payload_fraction ≠ 32#u8 := bne_iff_ne.mp ‹(leaf_payload_fraction != 32#u8) = true›
        have hf : (bs.getD 23 0 != 32) = true := by
          rw [getD_map_eq input 23 (by omega), ← leaf_payload_fraction_post]
          exact u8_bne_true_of_ne leaf_payload_fraction 32#u8 hne
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      · -- reserved zeroes ok + is_valid_header ok
        have h21 : max_payload_fraction = 64#u8 := by
          by_contra hne; exact ‹¬(max_payload_fraction != 64#u8) = true› (bne_iff_ne.mpr hne)
        have h22 : min_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(min_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have h23 : leaf_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(leaf_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have hf21 : (bs.getD 21 0 != 64) = false := by
          rw [getD_map_eq input 21 (by omega), ← max_payload_fraction_post, h21]; rfl
        have hf22 : (bs.getD 22 0 != 32) = false := by
          rw [getD_map_eq input 22 (by omega), ← min_payload_fraction_post, h22]; rfl
        have hf23 : (bs.getD 23 0 != 32) = false := by
          rw [getD_map_eq input 23 (by omega), ← leaf_payload_fraction_post, h23]; rfl
        have hrz : ((bs.drop 72).take 20 != List.replicate 20 (0 : UInt8)) = false := by
          rw [bne, (reserved_zeroes_iff input (by omega)).mpr (b1_post.mp ‹b1 = true›)]; rfl
        let hdr : DatabaseHeader :=
          { page_size := ps, write_version := write_version, read_version := read_version,
            reserved_space := reserved_space, file_change_counter := i1, database_size_pages := i2,
            first_freelist_trunk_page := i3, total_freelist_pages := i4, schema_cookie := i5,
            schema_format := i6, default_page_cache_size := i7, largest_root_btree_page := i8,
            text_encoding := i9, user_version := i10, incremental_vacuum_mode := i11,
            application_id := i12, version_valid_for := i13, sqlite_version_number := i14 }
        have hspec_eq :
            ({ pageSize := if readU16BeSpec bs 16 == 1 then 65536 else (readU16BeSpec bs 16).toUInt32
             , writeVersion := bs.getD 18 0
             , readVersion := bs.getD 19 0
             , reservedSpace := bs.getD 20 0
             , fileChangeCounter := readU32BeSpec bs 24
             , databaseSizePages := readU32BeSpec bs 28
             , firstFreelistTrunkPage := readU32BeSpec bs 32
             , totalFreelistPages := readU32BeSpec bs 36
             , schemaCookie := readU32BeSpec bs 40
             , schemaFormat := readU32BeSpec bs 44
             , defaultPageCacheSize := readU32BeSpec bs 48
             , largestRootBtreePage := readU32BeSpec bs 52
             , textEncoding := readU32BeSpec bs 56
             , userVersion := readU32BeSpec bs 60
             , incrementalVacuumMode := readU32BeSpec bs 64
             , applicationId := readU32BeSpec bs 68
             , versionValidFor := readU32BeSpec bs 92
             , sqliteVersionNumber := readU32BeSpec bs 96 } : HeaderSpec) = toHeaderSpec hdr := by
          unfold toHeaderSpec hdr; dsimp only; congr 1
          · exact hps_eq.symm
          · rw [getD_map_eq input 18 (by omega), ← write_version_post]; rfl
          · rw [getD_map_eq input 19 (by omega), ← read_version_post]; rfl
          · rw [getD_map_eq input 20 (by omega), ← reserved_space_post]; rfl
          · exact (readU32BeSpec_eq input 24 i1 (by omega) i1_post).symm
          · exact (readU32BeSpec_eq input 28 i2 (by omega) i2_post).symm
          · exact (readU32BeSpec_eq input 32 i3 (by omega) i3_post).symm
          · exact (readU32BeSpec_eq input 36 i4 (by omega) i4_post).symm
          · exact (readU32BeSpec_eq input 40 i5 (by omega) i5_post).symm
          · exact (readU32BeSpec_eq input 44 i6 (by omega) i6_post).symm
          · exact (readU32BeSpec_eq input 48 i7 (by omega) i7_post).symm
          · exact (readU32BeSpec_eq input 52 i8 (by omega) i8_post).symm
          · exact (readU32BeSpec_eq input 56 i9 (by omega) i9_post).symm
          · exact (readU32BeSpec_eq input 60 i10 (by omega) i10_post).symm
          · exact (readU32BeSpec_eq input 64 i11 (by omega) i11_post).symm
          · exact (readU32BeSpec_eq input 68 i12 (by omega) i12_post).symm
          · exact (readU32BeSpec_eq input 92 i13 (by omega) i13_post).symm
          · exact (readU32BeSpec_eq input 96 i14 (by omega) i14_post).symm
        have hv_spec : isValidHeaderSpec (toHeaderSpec hdr) = true :=
          (validHeader_iff_spec hdr).mp (b2_post.mp ‹b2 = true›)
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf21, hf22, hf23, hrz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [hspec_eq, hv_spec]
        exact ⟨hdr, rfl, rfl, hv_spec⟩
      · -- reserved zeroes ok + is_valid_header false
        have h21 : max_payload_fraction = 64#u8 := by
          by_contra hne; exact ‹¬(max_payload_fraction != 64#u8) = true› (bne_iff_ne.mpr hne)
        have h22 : min_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(min_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have h23 : leaf_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(leaf_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have hf21 : (bs.getD 21 0 != 64) = false := by
          rw [getD_map_eq input 21 (by omega), ← max_payload_fraction_post, h21]; rfl
        have hf22 : (bs.getD 22 0 != 32) = false := by
          rw [getD_map_eq input 22 (by omega), ← min_payload_fraction_post, h22]; rfl
        have hf23 : (bs.getD 23 0 != 32) = false := by
          rw [getD_map_eq input 23 (by omega), ← leaf_payload_fraction_post, h23]; rfl
        have hrz : ((bs.drop 72).take 20 != List.replicate 20 (0 : UInt8)) = false := by
          rw [bne, (reserved_zeroes_iff input (by omega)).mpr (b1_post.mp ‹b1 = true›)]; rfl
        let hdr : DatabaseHeader :=
          { page_size := ps, write_version := write_version, read_version := read_version,
            reserved_space := reserved_space, file_change_counter := i1, database_size_pages := i2,
            first_freelist_trunk_page := i3, total_freelist_pages := i4, schema_cookie := i5,
            schema_format := i6, default_page_cache_size := i7, largest_root_btree_page := i8,
            text_encoding := i9, user_version := i10, incremental_vacuum_mode := i11,
            application_id := i12, version_valid_for := i13, sqlite_version_number := i14 }
        have hspec_eq :
            ({ pageSize := if readU16BeSpec bs 16 == 1 then 65536 else (readU16BeSpec bs 16).toUInt32
             , writeVersion := bs.getD 18 0
             , readVersion := bs.getD 19 0
             , reservedSpace := bs.getD 20 0
             , fileChangeCounter := readU32BeSpec bs 24
             , databaseSizePages := readU32BeSpec bs 28
             , firstFreelistTrunkPage := readU32BeSpec bs 32
             , totalFreelistPages := readU32BeSpec bs 36
             , schemaCookie := readU32BeSpec bs 40
             , schemaFormat := readU32BeSpec bs 44
             , defaultPageCacheSize := readU32BeSpec bs 48
             , largestRootBtreePage := readU32BeSpec bs 52
             , textEncoding := readU32BeSpec bs 56
             , userVersion := readU32BeSpec bs 60
             , incrementalVacuumMode := readU32BeSpec bs 64
             , applicationId := readU32BeSpec bs 68
             , versionValidFor := readU32BeSpec bs 92
             , sqliteVersionNumber := readU32BeSpec bs 96 } : HeaderSpec) = toHeaderSpec hdr := by
          unfold toHeaderSpec hdr; dsimp only; congr 1
          · exact hps_eq.symm
          · rw [getD_map_eq input 18 (by omega), ← write_version_post]; rfl
          · rw [getD_map_eq input 19 (by omega), ← read_version_post]; rfl
          · rw [getD_map_eq input 20 (by omega), ← reserved_space_post]; rfl
          · exact (readU32BeSpec_eq input 24 i1 (by omega) i1_post).symm
          · exact (readU32BeSpec_eq input 28 i2 (by omega) i2_post).symm
          · exact (readU32BeSpec_eq input 32 i3 (by omega) i3_post).symm
          · exact (readU32BeSpec_eq input 36 i4 (by omega) i4_post).symm
          · exact (readU32BeSpec_eq input 40 i5 (by omega) i5_post).symm
          · exact (readU32BeSpec_eq input 44 i6 (by omega) i6_post).symm
          · exact (readU32BeSpec_eq input 48 i7 (by omega) i7_post).symm
          · exact (readU32BeSpec_eq input 52 i8 (by omega) i8_post).symm
          · exact (readU32BeSpec_eq input 56 i9 (by omega) i9_post).symm
          · exact (readU32BeSpec_eq input 60 i10 (by omega) i10_post).symm
          · exact (readU32BeSpec_eq input 64 i11 (by omega) i11_post).symm
          · exact (readU32BeSpec_eq input 68 i12 (by omega) i12_post).symm
          · exact (readU32BeSpec_eq input 92 i13 (by omega) i13_post).symm
          · exact (readU32BeSpec_eq input 96 i14 (by omega) i14_post).symm
        have hv_false : isValidHeaderSpec (toHeaderSpec hdr) = false :=
          Bool.eq_false_iff.mpr (fun hv => ‹¬b2 = true› (b2_post.mpr ((validHeader_iff_spec hdr).mpr hv)))
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf21, hf22, hf23, hrz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [hspec_eq, hv_false]; simp
      · -- reserved zeroes failed
        have h21 : max_payload_fraction = 64#u8 := by
          by_contra hne; exact ‹¬(max_payload_fraction != 64#u8) = true› (bne_iff_ne.mpr hne)
        have h22 : min_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(min_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have h23 : leaf_payload_fraction = 32#u8 := by
          by_contra hne; exact ‹¬(leaf_payload_fraction != 32#u8) = true› (bne_iff_ne.mpr hne)
        have hf21 : (bs.getD 21 0 != 64) = false := by
          rw [getD_map_eq input 21 (by omega), ← max_payload_fraction_post, h21]; rfl
        have hf22 : (bs.getD 22 0 != 32) = false := by
          rw [getD_map_eq input 22 (by omega), ← min_payload_fraction_post, h22]; rfl
        have hf23 : (bs.getD 23 0 != 32) = false := by
          rw [getD_map_eq input 23 (by omega), ← leaf_payload_fraction_post, h23]; rfl
        have hrz : ((bs.drop 72).take 20 != List.replicate 20 (0 : UInt8)) = true := by
          have hnot : ¬(((bs.drop 72).take 20 == List.replicate 20 (0 : UInt8)) = true) :=
            fun h => ‹¬b1 = true› (b1_post.mpr ((reserved_zeroes_iff input (by omega)).mp h))
          rw [bne, Bool.eq_false_iff.mpr hnot]; rfl
        unfold specDecodeHeader
        simp only [hge, hmagic_bne, hf21, hf22, hf23, hrz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hps1 : page_size_raw = 1#u16
    · simp only [hps1, ↓reduceIte, bind_ok]
      have h1 : (readU16BeSpec bs 16 == 1) = true := by rw [← hps_spec, hps1]; rfl
      exact hps_branch 65536#u32 (by simp [h1])
    · simp only [hps1, ↓reduceIte, bind_ok]
      have hne1 : (readU16BeSpec bs 16 == 1) = false := by
        apply Bool.eq_false_iff.mpr
        rw [← hps_spec]
        intro h1
        rw [beq_iff_eq] at h1
        apply hps1
        apply UScalar.eq_of_val_eq
        exact congrArg UInt16.toNat h1
      exact hps_branch (UScalar.cast .U32 page_size_raw) (by
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        rw [← hps_spec]
        rfl)
  · -- magic failed
    have hlen100 : 100 ≤ input.val.length := by scalar_tac
    have hge : ¬(bs.length < sqliteHeaderSize) := by unfold sqliteHeaderSize; omega
    have hmagic_false : (bs.take 16 != sqliteHeaderMagicBytes) = true := by
      have hnot : ¬((bs.take 16 == sqliteHeaderMagicBytes) = true) :=
        fun h => ‹¬b = true› (b_post.mpr ((magic_take16_iff input (by omega)).mp h))
      simp [bne, Bool.eq_false_iff.mpr hnot]
    unfold specDecodeHeader; simp only [hge, hmagic_false, ↓reduceIte]

end VSqlite.Proofs.Header
