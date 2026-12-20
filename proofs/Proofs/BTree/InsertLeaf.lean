/-
  Kernel-checked Lean 4 proofs for B-tree leaf insertion, leaf splits, page allocation,
  sortedness, and balanced-leaves extraction (Phase 2.5 — Module 1 of 3).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Insert
import Proofs.BTree.Key
import Proofs.BTree.Ownership

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. `allocPageOwn` Ownership Preservation -/

theorem allocPageOwn_preserves_inv (st : OwnershipState)
    (hInv : OwnershipInv st.pageCount st.reserved st.free) :
    let res := allocPageOwn st
    OwnershipInv res.1.pageCount res.1.reserved res.1.free ∧
    res.2 ∉ st.reserved ∧
    res.2 ∈ res.1.reserved ∧
    (∀ q, q ∈ st.reserved → q ∈ res.1.reserved) := by
  unfold allocPageOwn
  cases hFree : st.free with
  | nil =>
      have hFresh := ownAllocFresh_preserves_inv st hInv
      refine ⟨hFresh.1, hFresh.2.2.1, ?_, ?_⟩
      · simp [ownAllocFresh]
      · intro q hq
        simp [ownAllocFresh, hq]
  | cons p rest =>
      have hpMem : p ∈ st.free := by simp [hFree]
      have hFrom := ownAllocFromFree_preserves_inv st p hInv hpMem
      refine ⟨hFrom.1, hFrom.2.1, hFrom.2.2.1, ?_⟩
      · intro q hq
        simp [ownAllocFromFree, hq]

/-! ### 2. `LawfulTotalOrder` & `OrderedMap.insert` Lemmas -/

theorem cmp_gt_of_lt {K : Type} {cmp : K → K → Ordering} (h : LawfulTotalOrder cmp)
    {a b : K} (hab : cmp a b = .lt) : cmp b a = .gt := by
  have hs := h.symm b a
  rw [hab] at hs
  exact hs

theorem cmp_lt_of_gt {K : Type} {cmp : K → K → Ordering} (h : LawfulTotalOrder cmp)
    {a b : K} (hab : cmp a b = .gt) : cmp b a = .lt := by
  have hs := h.symm b a
  rw [hab] at hs
  exact hs

theorem cmp_eq_symm {K : Type} {cmp : K → K → Ordering} (h : LawfulTotalOrder cmp)
    {a b : K} (hab : cmp a b = .eq) : cmp b a = .eq := by
  have hs := h.symm b a
  rw [hab] at hs
  exact hs

theorem orderedMap_insert_append_left {K V : Type} {cmp : K → K → Ordering}
    (m1 m2 : OrderedMap K V) (k : K) (v : V)
    (hRight : ∀ e ∈ m2, cmp k e.1 = .lt) :
    OrderedMap.insert cmp k v (m1 ++ m2) = OrderedMap.insert cmp k v m1 ++ m2 := by
  induction m1 with
  | nil =>
      cases m2 with
      | nil => rfl
      | cons hd tl =>
          have hlt := hRight hd (List.mem_cons_self ..)
          simp [OrderedMap.insert, hlt]
  | cons hd tl ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [List.cons_append, OrderedMap.insert]
      cases hcmp : cmp k ek with
      | lt => rfl
      | eq => rfl
      | gt =>
          rw [List.cons_append, ih]

theorem orderedMap_insert_append_right {K V : Type} {cmp : K → K → Ordering}
    (m1 m2 : OrderedMap K V) (k : K) (v : V)
    (hLeft : ∀ e ∈ m1, cmp k e.1 = .gt) :
    OrderedMap.insert cmp k v (m1 ++ m2) = m1 ++ OrderedMap.insert cmp k v m2 := by
  induction m1 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨ek, ev⟩
      have hgt := hLeft (ek, ev) (List.mem_cons_self ..)
      simp only [List.cons_append, OrderedMap.insert, hgt, List.cons.injEq, true_and]
      exact ih (fun e he => hLeft e (List.mem_cons_of_mem _ he))

theorem insertIndexKey_map_eq_orderedMap_insert (k : IndexKey) (entries : List IndexKey) :
    (insertIndexKey k entries).map (fun x => (x, ())) =
      OrderedMap.insert compareRecordBinary k () (entries.map (fun x => (x, ()))) := by
  induction entries with
  | nil => rfl
  | cons ek rest ih =>
      simp only [insertIndexKey, List.map_cons, OrderedMap.insert]
      cases compareRecordBinary k ek with
      | lt => rfl
      | eq => rfl
      | gt =>
          simp only [List.map_cons, List.cons.injEq, true_and]
          exact ih

/-! ### 3. Table Leaf Bounds, Insertion & Splitting -/

theorem tableKeyInBounds_mono_lo {lo1 lo2 hi : Option RowId} {k : RowId}
    (hLo : match lo1, lo2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRowid b a ≠ .lt)
    (hIn : tableKeyInBounds lo2 hi k = true) :
    tableKeyInBounds lo1 hi k = true := by
  simp only [tableKeyInBounds, Bool.and_eq_true] at hIn ⊢
  refine ⟨?_, hIn.2⟩
  cases lo1 with
  | none => rfl
  | some a =>
      cases lo2 with
      | none => exact False.elim hLo
      | some b =>
          simp only [beq_iff_eq] at hIn ⊢
          have hbk : compareRowid b k = .lt := cmp_lt_of_gt compareRowid_lawful hIn.1
          cases hba : compareRowid b a with
          | lt => exact absurd hba hLo
          | eq =>
              have hab : compareRowid a b = .eq := cmp_eq_symm compareRowid_lawful hba
              exact cmp_gt_of_lt compareRowid_lawful (compareRowid_lawful.lt_of_eq_of_lt a b k hab hbk)
          | gt =>
              have hab : compareRowid a b = .lt := cmp_lt_of_gt compareRowid_lawful hba
              exact cmp_gt_of_lt compareRowid_lawful (compareRowid_lawful.trans_lt a b k hab hbk)

theorem tableKeyInBounds_mono_hi {lo hi1 hi2 : Option RowId} {k : RowId}
    (hHi : match hi1, hi2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRowid b a ≠ .gt)
    (hIn : tableKeyInBounds lo hi2 k = true) :
    tableKeyInBounds lo hi1 k = true := by
  simp only [tableKeyInBounds, Bool.and_eq_true] at hIn ⊢
  refine ⟨hIn.1, ?_⟩
  cases hi1 with
  | none => rfl
  | some a =>
      cases hi2 with
      | none => exact False.elim hHi
      | some b =>
          simp only [bne_iff_ne, ne_eq] at hIn ⊢
          intro hgt
          have hak : compareRowid a k = .lt := cmp_lt_of_gt compareRowid_lawful hgt
          cases hba : compareRowid b a with
          | gt => exact absurd hba hHi
          | eq =>
              have hbk : compareRowid b k = .lt := compareRowid_lawful.lt_of_eq_of_lt b a k hba hak
              exact hIn.2 (cmp_gt_of_lt compareRowid_lawful hbk)
          | lt =>
              have hbk : compareRowid b k = .lt := compareRowid_lawful.trans_lt b a k hba hak
              exact hIn.2 (cmp_gt_of_lt compareRowid_lawful hbk)

theorem tableLeafEntriesValid_all_inBounds {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) :
    ∀ e ∈ entries, tableKeyInBounds lo hi e.1 = true := by
  induction entries generalizing lo with
  | nil => intro _ he; cases he
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hv.1
      · have hIn := ih hv.2 e hrest
        apply tableKeyInBounds_mono_lo _ hIn
        cases lo with
        | none => trivial
        | some a =>
            simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
            dsimp only
            rw [hv.1.1]
            decide

theorem tableLeafEntriesValid_insert {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true)
    {k : RowId} (hk : tableKeyInBounds lo hi k = true) (v : Payload) :
    tableLeafEntriesValid lo hi (OrderedMap.insert compareRowid k v entries) = true := by
  induction entries generalizing lo with
  | nil =>
      simp [OrderedMap.insert, tableLeafEntriesValid, hk]
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [OrderedMap.insert]
      cases hcmp : compareRowid k ek with
      | lt =>
          simp only [tableLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hk, ?_, hv.2⟩
          simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv ⊢
          exact ⟨cmp_gt_of_lt compareRowid_lawful hcmp, hv.1.2⟩
      | eq =>
          simp only [tableLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hk, ?_⟩
          have hStep : ∀ {m : List (RowId × Payload)},
              tableLeafEntriesValid (some ek) hi m = true →
              tableLeafEntriesValid (some k) hi m = true := by
            intro m hm
            cases m with
            | nil => rfl
            | cons hd2 tl2 =>
                rcases hd2 with ⟨k2, v2⟩
                simp only [tableLeafEntriesValid, Bool.and_eq_true] at hm ⊢
                refine ⟨?_, hm.2⟩
                apply tableKeyInBounds_mono_lo _ hm.1
                dsimp only
                rw [cmp_eq_symm compareRowid_lawful hcmp]; decide
          exact hStep hv.2
      | gt =>
          simp only [tableLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hv.1, ih hv.2 ?_⟩
          simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hk ⊢
          exact ⟨hcmp, hk.2⟩

theorem tableLeafEntriesValid_split {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true)
    {mid : Nat} (hMidPos : 0 < mid) (hMidLt : mid < entries.length) :
    let (left, sep, right) := splitTableLeafEntries entries mid
    tableKeyInBounds lo hi sep = true ∧
    tableLeafEntriesValid lo (some sep) left = true ∧
    tableLeafEntriesValid (some sep) hi right = true ∧
    left ++ right = entries := by
  induction entries generalizing lo mid with
  | nil => simp at hMidLt
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      cases mid with
      | zero => omega
      | succ m =>
          cases m with
          | zero =>
              simp only [splitTableLeafEntries, List.take_succ_cons, List.take_zero,
                List.drop_succ_cons, List.drop_zero, List.getLastD, List.getLast_singleton]
              refine ⟨hv.1, ?_, hv.2, rfl⟩
              simp only [tableLeafEntriesValid, Bool.and_eq_true, and_true,
                tableKeyInBounds, bne_iff_ne, ne_eq]
              simp only [tableKeyInBounds, Bool.and_eq_true] at hv
              refine ⟨hv.1.1, ?_⟩
              rw [compareRowid_lawful.refl ek]; decide
          | succ m' =>
              have hPos : 0 < m' + 1 := Nat.succ_pos _
              have hLt : m' + 1 < rest.length := by simp at hMidLt; omega
              have hRec := ih hv.2 hPos hLt
              have hTakeNe : rest.take (m' + 1) ≠ [] := by
                intro hEmpty
                have hLen : (rest.take (m' + 1)).length = 0 := by rw [hEmpty]; rfl
                rw [List.length_take] at hLen
                omega
              have hLast : ((ek, ev) :: rest.take (m' + 1)).getLastD (0, []) =
                  (rest.take (m' + 1)).getLastD (0, []) := by
                cases hT : rest.take (m' + 1) with
                | nil => exact absurd hT hTakeNe
                | cons _ _ => rfl
              simp only [splitTableLeafEntries, List.take_succ_cons, List.drop_succ_cons] at hRec ⊢
              rw [hLast]
              rcases hRec with ⟨hSep, hLeft, hRight, hApp⟩
              have hSepInLo : tableKeyInBounds lo hi ((rest.take (m' + 1)).getLastD (0, [])).1 = true := by
                apply tableKeyInBounds_mono_lo _ hSep
                cases lo with
                | none => trivial
                | some a =>
                    simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
                    dsimp only
                    rw [hv.1.1]; decide
              refine ⟨hSepInLo, ?_, hRight, by simp [hApp]⟩
              simp only [tableLeafEntriesValid, Bool.and_eq_true]
              refine ⟨?_, hLeft⟩
              simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hv hSep ⊢
              refine ⟨hv.1.1, ?_⟩
              have hlt : compareRowid ek ((rest.take (m' + 1)).getLastD (0, [])).1 = .lt :=
                cmp_lt_of_gt compareRowid_lawful hSep.1
              rw [hlt]; decide

/-! ### 4. Index Leaf Bounds, Insertion & Splitting -/

theorem indexKeyInBounds_mono_lo {lo1 lo2 hi : Option IndexKey} {k : IndexKey}
    (hLo : match lo1, lo2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRecordBinary b a ≠ .lt)
    (hIn : indexKeyInBounds lo2 hi k = true) :
    indexKeyInBounds lo1 hi k = true := by
  simp only [indexKeyInBounds, Bool.and_eq_true] at hIn ⊢
  refine ⟨?_, hIn.2⟩
  cases lo1 with
  | none => rfl
  | some a =>
      cases lo2 with
      | none => exact False.elim hLo
      | some b =>
          simp only [beq_iff_eq] at hIn ⊢
          have hbk := cmp_lt_of_gt compareRecordBinary_lawful hIn.1
          cases hba : compareRecordBinary b a with
          | lt => exact absurd hba hLo
          | eq =>
              have hab := cmp_eq_symm compareRecordBinary_lawful hba
              exact cmp_gt_of_lt compareRecordBinary_lawful
                (compareRecordBinary_lawful.lt_of_eq_of_lt a b k hab hbk)
          | gt =>
              have hab := cmp_lt_of_gt compareRecordBinary_lawful hba
              exact cmp_gt_of_lt compareRecordBinary_lawful
                (compareRecordBinary_lawful.trans_lt a b k hab hbk)

theorem indexKeyInBounds_mono_hi {lo hi1 hi2 : Option IndexKey} {k : IndexKey}
    (hHi : match hi1, hi2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRecordBinary b a ≠ .gt)
    (hIn : indexKeyInBounds lo hi2 k = true) :
    indexKeyInBounds lo hi1 k = true := by
  simp only [indexKeyInBounds, Bool.and_eq_true] at hIn ⊢
  refine ⟨hIn.1, ?_⟩
  cases hi1 with
  | none => rfl
  | some a =>
      cases hi2 with
      | none => exact False.elim hHi
      | some b =>
          simp only [beq_iff_eq] at hIn ⊢
          cases hba : compareRecordBinary b a with
          | gt => exact absurd hba hHi
          | eq => exact compareRecordBinary_lawful.lt_of_lt_of_eq k b a hIn.2 hba
          | lt => exact compareRecordBinary_lawful.trans_lt k b a hIn.2 hba

theorem indexLeafEntriesValid_all_inBounds {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) :
    ∀ e ∈ entries, indexKeyInBounds lo hi e = true := by
  induction entries generalizing lo with
  | nil => intro _ he; cases he
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hv.1
      · have hIn := ih hv.2 e hrest
        apply indexKeyInBounds_mono_lo _ hIn
        cases lo with
        | none => trivial
        | some a =>
            simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
            dsimp only
            rw [hv.1.1]; decide

theorem indexLeafEntriesValid_insert {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true)
    {k : IndexKey} (hk : indexKeyInBounds lo hi k = true) :
    indexLeafEntriesValid lo hi (insertIndexKey k entries) = true := by
  induction entries generalizing lo with
  | nil => simp [insertIndexKey, indexLeafEntriesValid, hk]
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [insertIndexKey]
      cases hcmp : compareRecordBinary k ek with
      | lt =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hk, ?_, hv.2⟩
          simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv ⊢
          exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hcmp, hv.1.2⟩
      | eq =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hk, ?_⟩
          cases rest with
          | nil => rfl
          | cons k2 tl2 =>
              simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv ⊢
              refine ⟨?_, hv.2.2⟩
              apply indexKeyInBounds_mono_lo _ hv.2.1
              dsimp only
              rw [cmp_eq_symm compareRecordBinary_lawful hcmp]; decide
      | gt =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true]
          refine ⟨hv.1, ih hv.2 ?_⟩
          simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hk ⊢
          exact ⟨hcmp, hk.2⟩

theorem indexLeafEntriesValid_split {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true)
    {mid : Nat} (hMidLt : mid < entries.length) :
    let (left, sep, right) := splitIndexLeafEntries entries mid
    indexKeyInBounds lo hi sep = true ∧
    indexLeafEntriesValid lo (some sep) left = true ∧
    indexLeafEntriesValid (some sep) hi right = true ∧
    left ++ sep :: right = entries := by
  induction entries generalizing lo mid with
  | nil => simp at hMidLt
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      cases mid with
      | zero =>
          simp only [splitIndexLeafEntries, List.take_zero, List.drop_zero, List.nil_append,
            indexLeafEntriesValid]
          exact ⟨hv.1, trivial, hv.2, trivial⟩
      | succ m =>
          have hLt : m < rest.length := by simp at hMidLt; omega
          have hRec := ih hv.2 hLt
          simp only [splitIndexLeafEntries, List.take_succ_cons, List.drop_succ_cons] at hRec ⊢
          cases hDrop : rest.drop m with
          | nil =>
              have hLen : (rest.drop m).length = 0 := by rw [hDrop]; rfl
              rw [List.length_drop] at hLen; omega
          | cons sep right =>
              rw [hDrop] at hRec
              dsimp only at hRec ⊢
              rcases hRec with ⟨hSep, hLeft, hRight, hApp⟩
              have hSepInLo : indexKeyInBounds lo hi sep = true := by
                apply indexKeyInBounds_mono_lo _ hSep
                cases lo with
                | none => trivial
                | some a =>
                    simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
                    dsimp only
                    rw [hv.1.1]; decide
              refine ⟨hSepInLo, ?_, hRight, by simp [hApp]⟩
              simp only [indexLeafEntriesValid, Bool.and_eq_true]
              refine ⟨?_, hLeft⟩
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv hSep ⊢
              exact ⟨hv.1.1, cmp_lt_of_gt compareRecordBinary_lawful hSep.1⟩

end VSqlite.Proofs.BTree
