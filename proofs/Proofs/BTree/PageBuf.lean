/-
  Reusable byte-buffer (`patchBytes`/`sliceBytes`), big-endian integer, and
  `writeCells`/`writeFreeblocks` readback lemmas (`Proofs.BTree.PageBuf`).
-/
import Specs.BTree.Page
import Proofs.WalCodec

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Byte-Buffer `patchBytes` & `sliceBytes` Algebra -/

theorem patchBytes_length (bs data : List UInt8) (off : Nat)
    (h : off + data.length ≤ bs.length) :
    (patchBytes bs off data).length = bs.length := by
  unfold patchBytes
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem sliceBytes_patchBytes_eq (bs data : List UInt8) (off : Nat)
    (h : off + data.length ≤ bs.length) :
    sliceBytes (patchBytes bs off data) off data.length = data := by
  unfold sliceBytes patchBytes
  have htake : (bs.take off).length = off := by
    rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [List.take_append_of_le_length (by omega), List.take_length]

theorem sliceBytes_patchBytes_disjoint (bs data : List UInt8) (off1 len1 off2 : Nat)
    (hfit : off2 + data.length ≤ bs.length)
    (hdisj : IntervalsDisjoint off1 len1 off2 data.length) :
    sliceBytes (patchBytes bs off2 data) off1 len1 = sliceBytes bs off1 len1 := by
  unfold sliceBytes patchBytes
  have htake : (bs.take off2).length = off2 := by
    rw [List.length_take]; omega
  rcases hdisj with hleft | hright
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by rw [List.length_drop, htake]; omega)]
    rw [List.take_drop, List.take_take, Nat.min_eq_left hleft, List.take_drop]
  · have hpre : (bs.take off2 ++ data).length = off2 + data.length := by
      rw [List.length_append, htake]
    rw [List.drop_append]
    have hge : (bs.take off2 ++ data).length ≤ off1 := by omega
    rw [List.drop_eq_nil_of_le hge, List.nil_append, hpre, List.drop_drop]
    have heq : off2 + data.length + (off1 - (off2 + data.length)) = off1 := by omega
    rw [heq]

theorem sliceBytes_sub (bs : List UInt8) (off len subOff subLen : Nat)
    (h : subOff + subLen ≤ len) :
    sliceBytes (sliceBytes bs off len) subOff subLen = sliceBytes bs (off + subOff) subLen := by
  unfold sliceBytes
  rw [List.drop_take, List.take_take, List.drop_drop]
  have hmin : min subLen (len - subOff) = subLen := by omega
  rw [hmin]

theorem getElem?_of_sliceBytes (bs data : List UInt8) (off len i : Nat)
    (hs : sliceBytes bs off len = data) (hi : i < len) :
    bs[off + i]? = data[i]? := by
  rw [← hs]
  unfold sliceBytes
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem sliceBytes_append_split (bs : List UInt8) (off len1 len2 : Nat) :
    sliceBytes bs off (len1 + len2) = sliceBytes bs off len1 ++ sliceBytes bs (off + len1) len2 := by
  unfold sliceBytes
  rw [← List.take_append_drop len1 ((bs.drop off).take (len1 + len2))]
  congr 1
  · rw [List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_take, List.drop_drop]
    have : len1 + len2 - len1 = len2 := by omega
    rw [this]

/-! ### Big-Endian Integer Round-Trip Lemmas -/

theorem writeBeU16_length (n : Nat) : (writeBeU16 n).length = 2 := rfl

theorem writeBeU32_length (x : UInt32) : (writeBeU32 x).length = 4 := rfl

theorem readBeU16At_of_slice (bs : List UInt8) (off n : Nat) (hn : n < 65536)
    (hs : sliceBytes bs off 2 = writeBeU16 n) :
    readBeU16At bs off = some n := by
  unfold readBeU16At
  rw [hs]
  unfold writeBeU16
  simp only [Option.some.injEq]
  have h1 : (UInt8.ofNat (n / 256)).toNat = n / 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  omega

theorem readBeU32List_writeBeU32 (x : UInt32) :
    readBeU32List (writeBeU32 x) = some x := by
  unfold readBeU32List writeBeU32
  exact congrArg some (VSqlite.Proofs.WalCodec.readBeU32_writeBeU32 x)

theorem readBeU32At_of_slice (bs : List UInt8) (off : Nat) (x : UInt32)
    (hs : sliceBytes bs off 4 = writeBeU32 x) :
    readBeU32At bs off = some x := by
  unfold readBeU32At
  rw [hs]
  exact readBeU32List_writeBeU32 x

/-! ### Helper Bounds & Freeblock Ordering -/

theorem pageConfig_bounds {cfg : PageConfig} (h : cfg.isValid = true) :
    cfg.pageSize ≤ 65536 ∧ cfg.reservedBytes ≤ 255 ∧
    minUsablePageSizeNat ≤ cfg.usableSize ∧
    cfg.usableSize + cfg.reservedBytes = cfg.pageSize ∧
    cfg.usableSize ≤ 65536 := by
  unfold PageConfig.isValid isValidPageSizeNat PageConfig.usableSize at h
  unfold PageConfig.usableSize
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

theorem freeblock_chain_ge_head :
    ∀ (xs : List Freeblock) (lb : Nat),
      FreeblockChainOrdered xs →
      (∀ x ∈ xs, minFreeblockSize ≤ x.size) →
      (∀ x rest', xs = x :: rest' → lb ≤ x.offset) →
      ∀ x ∈ xs, lb ≤ x.offset := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ hm; simp at hm
  | cons a as ih =>
      intro lb ho hs hhd x hx
      simp only [List.mem_cons] at hx
      rcases hx with hEq | hmem
      · subst hEq; exact hhd x as rfl
      · cases as with
        | nil => simp at hmem
        | cons b bs =>
            rcases ho with ⟨hab, hobs⟩
            have ha_lb := hhd a (b :: bs) rfl
            have hge := ih (a.offset + a.size) hobs
              (fun y hy => hs y (by simp [hy]))
              (fun y _ heq => by injection heq with hy _; subst hy; exact hab) x hmem
            omega

theorem freeblock_chain_length_bound :
    ∀ (fbs : List Freeblock) (lo usable : Nat),
      (∀ fb ∈ fbs, minFreeblockSize ≤ fb.size ∧ lo ≤ fb.offset ∧ fb.offset + fb.size ≤ usable) →
      FreeblockChainOrdered fbs →
      fbs.length * minFreeblockSize ≤ usable - lo
  | [], _, _, _, _ => by simp
  | [fb], lo, usable, hval, _ => by
      have ⟨hsz, hlo, hhi⟩ := hval fb (by simp)
      simp only [List.length_singleton, Nat.one_mul]
      omega
  | fb1 :: fb2 :: rest, lo, usable, hval, hord => by
      have ⟨hsz1, hlo1, hhi1⟩ := hval fb1 (by simp)
      rcases hord with ⟨hstep, hordRest⟩
      have hrest := freeblock_chain_length_bound (fb2 :: rest) (fb1.offset + fb1.size) usable
        (fun fb hfb => by
          have ⟨hs, _, hh⟩ := hval fb (by simp [hfb])
          have hfb2 := freeblock_chain_ge_head (fb2 :: rest) fb2.offset hordRest
            (fun y hy => (hval y (by simp [hy])).1)
            (fun y _ heq => by injection heq with hy _; subst hy; exact Nat.le_refl _) fb hfb
          exact ⟨hs, by omega, hh⟩)
        hordRest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hrest ⊢
      omega

theorem pairwiseDisjoint_append_left {xs ys : List (Nat × Nat)}
    (h : PairwiseDisjoint (xs ++ ys)) : PairwiseDisjoint xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
      simp only [List.cons_append, PairwiseDisjoint] at h
      exact ⟨fun p hp => h.1 p (List.mem_append_left ys hp), ih h.2⟩

theorem pairwiseDisjoint_cross {xs ys : List (Nat × Nat)}
    (h : PairwiseDisjoint (xs ++ ys)) :
    ∀ a ∈ xs, ∀ b ∈ ys, IntervalsDisjoint a.1 a.2 b.1 b.2 := by
  induction xs with
  | nil => intro a ha; simp at ha
  | cons hd tl ih =>
      simp only [List.cons_append, PairwiseDisjoint] at h
      intro a ha b hb
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact h.1 b (List.mem_append_right tl hb)
      · exact ih h.2 a hmem b hb

theorem intervalsDisjoint_symm {a b c d : Nat} (h : IntervalsDisjoint a b c d) :
    IntervalsDisjoint c d a b := by
  unfold IntervalsDisjoint at h ⊢; omega

/-! ### `writeCells` and `writeFreeblocks` Properties -/

theorem writeCells_length (ptrStart : Nat) :
    ∀ (idx : Nat) (cells : List CellSlot) (buf : List UInt8),
      (∀ i < cells.length, ptrStart + (idx + i) * 2 + 2 ≤ buf.length) →
      (∀ c ∈ cells, c.offset + c.data.length ≤ buf.length) →
      (writeCells ptrStart idx cells buf).length = buf.length
  | _, [], _, _, _ => rfl
  | idx, c :: rest, buf, hptrs, hcells => by
      unfold writeCells
      have hp0 : ptrStart + idx * 2 + (writeBeU16 c.offset).length ≤ buf.length := by
        have := hptrs 0 (by simp); simpa [writeBeU16_length] using this
      have hlen1 := patchBytes_length buf (writeBeU16 c.offset) (ptrStart + idx * 2) hp0
      have hc0 : c.offset + c.data.length ≤ (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)).length := by
        rw [hlen1]; exact hcells c (by simp)
      have hlen2 : (patchBytes (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)) c.offset c.data).length = buf.length := by
        rw [patchBytes_length _ _ _ hc0, hlen1]
      rw [writeCells_length ptrStart (idx + 1) rest _ _ _, hlen2]
      · intro i hi; rw [hlen2]
        have := hptrs (i + 1) (by simp; omega)
        have heq : idx + 1 + i = idx + (i + 1) := by omega
        rw [heq]; exact this
      · intro c' hc'; rw [hlen2]; exact hcells c' (by simp [hc'])

theorem writeCells_slice_disjoint (ptrStart : Nat) :
    ∀ (idx : Nat) (cells : List CellSlot) (buf : List UInt8) (off len : Nat),
      (∀ i < cells.length, ptrStart + (idx + i) * 2 + 2 ≤ buf.length) →
      (∀ c ∈ cells, c.offset + c.data.length ≤ buf.length) →
      (∀ i < cells.length, IntervalsDisjoint off len (ptrStart + (idx + i) * 2) 2) →
      (∀ c ∈ cells, IntervalsDisjoint off len c.offset c.data.length) →
      sliceBytes (writeCells ptrStart idx cells buf) off len = sliceBytes buf off len
  | _, [], _, _, _, _, _, _, _ => rfl
  | idx, c :: rest, buf, off, len, hptrs, hcells, hdisjP, hdisjC => by
      unfold writeCells
      have hp0 : ptrStart + idx * 2 + (writeBeU16 c.offset).length ≤ buf.length := by
        have := hptrs 0 (by simp); simpa [writeBeU16_length] using this
      have hlen1 := patchBytes_length buf (writeBeU16 c.offset) (ptrStart + idx * 2) hp0
      have hc0 : c.offset + c.data.length ≤ (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)).length := by
        rw [hlen1]; exact hcells c (by simp)
      have hlen2 : (patchBytes (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)) c.offset c.data).length = buf.length := by
        rw [patchBytes_length _ _ _ hc0, hlen1]
      rw [writeCells_slice_disjoint ptrStart (idx + 1) rest _ off len]
      · rw [sliceBytes_patchBytes_disjoint _ _ _ _ _ hc0 (hdisjC c (by simp))]
        rw [sliceBytes_patchBytes_disjoint _ _ _ _ _ hp0]
        simpa [writeBeU16_length] using hdisjP 0 (by simp)
      · intro i hi; rw [hlen2]
        have := hptrs (i + 1) (by simp; omega)
        have heq : idx + 1 + i = idx + (i + 1) := by omega
        rw [heq]; exact this
      · intro c' hc'; rw [hlen2]; exact hcells c' (by simp [hc'])
      · intro i hi
        have := hdisjP (i + 1) (by simp; omega)
        have heq : idx + 1 + i = idx + (i + 1) := by omega
        rw [heq]; exact this
      · intro c' hc'; exact hdisjC c' (by simp [hc'])

theorem writeCells_readback (ptrStart : Nat) :
    ∀ (idx : Nat) (cells : List CellSlot) (buf : List UInt8),
      (∀ i < cells.length, ptrStart + (idx + i) * 2 + 2 ≤ buf.length) →
      (∀ c ∈ cells, c.offset + c.data.length ≤ buf.length) →
      (∀ i < cells.length, ∀ c ∈ cells, IntervalsDisjoint (ptrStart + (idx + i) * 2) 2 c.offset c.data.length) →
      PairwiseDisjoint (cells.map (fun c => (c.offset, c.data.length))) →
      (∀ i (hi : i < cells.length),
        sliceBytes (writeCells ptrStart idx cells buf) (ptrStart + (idx + i) * 2) 2 =
          writeBeU16 cells[i].offset) ∧
      (∀ c ∈ cells,
        sliceBytes (writeCells ptrStart idx cells buf) c.offset c.data.length = c.data)
  | _, [], _, _, _, _, _ => ⟨fun _ hi => by simp at hi, fun _ hc => by simp at hc⟩
  | idx, c :: rest, buf, hptrs, hcells, hpcDisj, hccDisj => by
      unfold writeCells
      simp only [List.map_cons, PairwiseDisjoint] at hccDisj
      rcases hccDisj with ⟨hcDisjRest, hrestDisj⟩
      have hp0 : ptrStart + idx * 2 + (writeBeU16 c.offset).length ≤ buf.length := by
        have := hptrs 0 (by simp); simpa [writeBeU16_length] using this
      have hlen1 := patchBytes_length buf (writeBeU16 c.offset) (ptrStart + idx * 2) hp0
      have hc0 : c.offset + c.data.length ≤ (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)).length := by
        rw [hlen1]; exact hcells c (by simp)
      have hlen2 : (patchBytes (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)) c.offset c.data).length = buf.length := by
        rw [patchBytes_length _ _ _ hc0, hlen1]
      have hptrsRest : ∀ i < rest.length, ptrStart + (idx + 1 + i) * 2 + 2 ≤ buf.length := by
        intro i hi
        have := hptrs (i + 1) (by simp; omega)
        have heq : idx + 1 + i = idx + (i + 1) := by omega
        rw [heq]; exact this
      have hcellsRest : ∀ c' ∈ rest, c'.offset + c'.data.length ≤ buf.length :=
        fun c' hc' => hcells c' (by simp [hc'])
      have hih := writeCells_readback ptrStart (idx + 1) rest
        (patchBytes (patchBytes buf (ptrStart + idx * 2) (writeBeU16 c.offset)) c.offset c.data)
        (fun i hi => by rw [hlen2]; exact hptrsRest i hi)
        (fun c' hc' => by rw [hlen2]; exact hcellsRest c' hc')
        (fun i hi c' hc' => by
          have := hpcDisj (i + 1) (by simp; omega) c' (by simp [hc'])
          have heq : idx + 1 + i = idx + (i + 1) := by omega
          rw [heq]; exact this)
        hrestDisj
      constructor
      · intro i hi
        cases i with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [writeCells_slice_disjoint ptrStart (idx + 1) rest _ (ptrStart + idx * 2) 2
                (fun j hj => by rw [hlen2]; exact hptrsRest j hj)
                (fun c' hc' => by rw [hlen2]; exact hcellsRest c' hc')
                (fun j _ => Or.inl (by omega))
                (fun c' hc' => by simpa using hpcDisj 0 (by simp) c' (by simp [hc']))]
            rw [sliceBytes_patchBytes_disjoint _ _ _ _ _ hc0 (by simpa using hpcDisj 0 (by simp) c (by simp))]
            simpa [writeBeU16_length] using sliceBytes_patchBytes_eq buf (writeBeU16 c.offset) (ptrStart + idx * 2) hp0
        | succ j =>
            have hj : j < rest.length := by simp at hi; omega
            have := hih.1 j hj
            have heq : idx + 1 + j = idx + (j + 1) := by omega
            simpa [heq] using this
      · intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with hEq | hmem
        · subst hEq
          rw [writeCells_slice_disjoint ptrStart (idx + 1) rest _ c'.offset c'.data.length
              (fun j hj => by rw [hlen2]; exact hptrsRest j hj)
              (fun c'' hc'' => by rw [hlen2]; exact hcellsRest c'' hc'')
              (fun j hj => by
                have := hpcDisj (j + 1) (by simp; omega) c' (by simp)
                have heq : idx + 1 + j = idx + (j + 1) := by omega
                rw [heq]; exact intervalsDisjoint_symm this)
              (fun c'' hc'' => hcDisjRest (c''.offset, c''.data.length) (List.mem_map_of_mem hc''))]
          exact sliceBytes_patchBytes_eq _ c'.data c'.offset hc0
        · exact hih.2 c' hmem

theorem writeFreeblocks_length :
    ∀ (fbs : List Freeblock) (buf : List UInt8),
      (∀ fb ∈ fbs, fb.offset + 4 ≤ buf.length) →
      (writeFreeblocks fbs buf).length = buf.length
  | [], _, _ => rfl
  | [fb], buf, h => by
      unfold writeFreeblocks
      exact patchBytes_length buf _ fb.offset (by simpa [writeBeU16_length] using h fb (by simp))
  | fb1 :: fb2 :: rest, buf, h => by
      unfold writeFreeblocks
      have h1 : fb1.offset + (writeBeU16 fb2.offset ++ writeBeU16 fb1.size).length ≤ buf.length := by
        simpa [writeBeU16_length] using h fb1 (by simp)
      have hlen1 := patchBytes_length buf _ fb1.offset h1
      rw [writeFreeblocks_length (fb2 :: rest) _ (fun fb hfb => by rw [hlen1]; exact h fb (by simp [hfb])), hlen1]

theorem writeFreeblocks_slice_disjoint :
    ∀ (fbs : List Freeblock) (buf : List UInt8) (off len : Nat),
      (∀ fb ∈ fbs, fb.offset + 4 ≤ buf.length) →
      (∀ fb ∈ fbs, IntervalsDisjoint off len fb.offset 4) →
      sliceBytes (writeFreeblocks fbs buf) off len = sliceBytes buf off len
  | [], _, _, _, _, _ => rfl
  | [fb], buf, off, len, hfit, hdisj => by
      unfold writeFreeblocks
      exact sliceBytes_patchBytes_disjoint buf _ off len fb.offset
        (by simpa [writeBeU16_length] using hfit fb (by simp))
        (by simpa [writeBeU16_length] using hdisj fb (by simp))
  | fb1 :: fb2 :: rest, buf, off, len, hfit, hdisj => by
      unfold writeFreeblocks
      have h1 : fb1.offset + (writeBeU16 fb2.offset ++ writeBeU16 fb1.size).length ≤ buf.length := by
        simpa [writeBeU16_length] using hfit fb1 (by simp)
      have hlen1 := patchBytes_length buf _ fb1.offset h1
      rw [writeFreeblocks_slice_disjoint (fb2 :: rest) _ off len
          (fun fb hfb => by rw [hlen1]; exact hfit fb (by simp [hfb]))
          (fun fb hfb => hdisj fb (by simp [hfb]))]
      exact sliceBytes_patchBytes_disjoint buf _ off len fb1.offset h1
        (by simpa [writeBeU16_length] using hdisj fb1 (by simp))

theorem writeFreeblocks_readback :
    ∀ (fbs : List Freeblock) (buf : List UInt8),
      (∀ fb ∈ fbs, minFreeblockSize ≤ fb.size ∧ fb.offset + fb.size ≤ buf.length) →
      FreeblockChainOrdered fbs →
      ∀ i (hi : i < fbs.length),
        let nextOff := if h' : i + 1 < fbs.length then fbs[i + 1].offset else 0
        sliceBytes (writeFreeblocks fbs buf) fbs[i].offset 4 =
          writeBeU16 nextOff ++ writeBeU16 fbs[i].size
  | [], _, _, _, _, hi => by simp at hi
  | [fb], buf, hval, _, i, hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      unfold writeFreeblocks
      have ⟨hsz, hle⟩ := hval fb (by simp)
      have hfit : fb.offset + (writeBeU16 0 ++ writeBeU16 fb.size).length ≤ buf.length := by
        simp [writeBeU16_length]; unfold minFreeblockSize at hsz; omega
      simpa [writeBeU16_length] using sliceBytes_patchBytes_eq buf (writeBeU16 0 ++ writeBeU16 fb.size) fb.offset hfit
  | fb1 :: fb2 :: rest, buf, hval, hord, i, hi => by
      unfold writeFreeblocks
      rcases hord with ⟨hstep, hordRest⟩
      have ⟨hsz1, hle1⟩ := hval fb1 (by simp)
      have hfit1 : fb1.offset + (writeBeU16 fb2.offset ++ writeBeU16 fb1.size).length ≤ buf.length := by
        simp [writeBeU16_length]; unfold minFreeblockSize at hsz1; omega
      have hlen1 := patchBytes_length buf _ fb1.offset hfit1
      cases i with
      | zero =>
          simp only [List.length_cons, Nat.lt_add_of_pos_left (Nat.zero_lt_succ _), dite_true,
            List.getElem_cons_zero, List.getElem_cons_succ]
          have hgeAll : ∀ fb ∈ (fb2 :: rest), fb1.offset + 4 ≤ fb.offset := by
            intro fb hfb
            have hfb2 := freeblock_chain_ge_head (fb2 :: rest) fb2.offset hordRest
              (fun y hy => (hval y (by simp [hy])).1)
              (fun y _ heq => by injection heq with hy _; subst hy; exact Nat.le_refl _) fb hfb
            unfold minFreeblockSize at hsz1; omega
          rw [writeFreeblocks_slice_disjoint (fb2 :: rest) _ fb1.offset 4
              (fun fb hfb => by
                rw [hlen1]
                have ⟨hs, hh⟩ := hval fb (by simp [hfb])
                unfold minFreeblockSize at hs; omega)
              (fun fb hfb => Or.inl (hgeAll fb hfb))]
          simpa [writeBeU16_length] using
            sliceBytes_patchBytes_eq buf (writeBeU16 fb2.offset ++ writeBeU16 fb1.size) fb1.offset hfit1
      | succ j =>
          have hj : j < (fb2 :: rest).length := by simp at hi ⊢; omega
          have hih := writeFreeblocks_readback (fb2 :: rest)
            (patchBytes buf fb1.offset (writeBeU16 fb2.offset ++ writeBeU16 fb1.size))
            (fun fb hfb => by rw [hlen1]; exact hval fb (by simp [hfb]))
            hordRest j hj
          simpa using hih

end VSqlite.Proofs.BTree
