/-
  Kernel-checked Lean 4 proofs of B-tree point-lookup refinement (Phase 2.4):
  - `lookup_table_refines`
  - `lookup_index_refines`
-/
import Specs.BTree.Cursor
import Proofs.BTree.Key

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Generic `LawfulTotalOrder` & `OrderedMap.lookup` Helpers -/

theorem ordering_gt_iff_lt {α : Type} {cmp : α → α → Ordering}
    (h : LawfulTotalOrder cmp) (a b : α) :
    cmp a b = .gt ↔ cmp b a = .lt := by
  have hs := h.symm a b
  cases hba : cmp b a <;> simp [hba, Ordering.swap] at hs <;> simp [hs]

theorem ordering_eq_comm {α : Type} {cmp : α → α → Ordering}
    (h : LawfulTotalOrder cmp) (a b : α) :
    cmp a b = .eq ↔ cmp b a = .eq := by
  have hs := h.symm a b
  cases hba : cmp b a <;> simp [hba, Ordering.swap] at hs <;> simp [hs]

theorem orderedMap_lookup_append {K V : Type} (cmp : K → K → Ordering)
    (m1 m2 : OrderedMap K V) (k : K) :
    OrderedMap.lookup cmp (m1 ++ m2) k =
      match OrderedMap.lookup cmp m1 k with
      | some v => some v
      | none => OrderedMap.lookup cmp m2 k := by
  induction m1 with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [List.cons_append, OrderedMap.lookup]
      cases cmp k ek == .eq <;> simp [ih]

theorem orderedMap_lookup_none_of_all_ne {K V : Type} (cmp : K → K → Ordering)
    (m : OrderedMap K V) (k : K)
    (hne : ∀ e ∈ m, cmp k e.1 ≠ .eq) :
    OrderedMap.lookup cmp m k = none := by
  induction m with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [OrderedMap.lookup]
      have h1 : cmp k ek ≠ .eq := hne (ek, ev) (List.mem_cons_self ..)
      have hbeq : (cmp k ek == .eq) = false := by
        cases hc : cmp k ek <;> simp_all
      rw [hbeq]
      exact ih (fun e he => hne e (List.mem_cons_of_mem _ he))

/-! ### Key-Bound Invariants for `AbsTable` and `AbsIndex` -/

theorem tableKeyInBounds_weaken_lo {lo hi : Option RowId} {a k : RowId}
    (ha : tableKeyInBounds lo hi a = true)
    (hk : tableKeyInBounds (some a) hi k = true) :
    tableKeyInBounds lo hi k = true := by
  cases lo with
  | none =>
      simp only [tableKeyInBounds, Bool.and_eq_true] at hk ⊢
      exact ⟨trivial, hk.2⟩
  | some l =>
      simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at ha hk ⊢
      refine ⟨?_, hk.2⟩
      have hla : compareRowid l a = .lt := (ordering_gt_iff_lt compareRowid_lawful a l).mp ha.1
      have hak : compareRowid a k = .lt := (ordering_gt_iff_lt compareRowid_lawful k a).mp hk.1
      exact (ordering_gt_iff_lt compareRowid_lawful k l).mpr
        (compareRowid_lawful.trans_lt l a k hla hak)

theorem tableLeaf_keys_in_bounds {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) :
    ∀ e ∈ entries, tableKeyInBounds lo hi e.1 = true := by
  induction entries generalizing lo with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
      rcases hd with ⟨k, v⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hrest
      · exact hv.1
      · exact tableKeyInBounds_weaken_lo hv.1 (ih hv.2 e hrest)

theorem absTable_keys_in_bounds :
    ∀ h t lo hi, TableTreeInv lo hi h t →
      ∀ e ∈ AbsTable t, tableKeyInBounds lo hi e.1 = true := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv
      cases t with
      | interior _ _ _ => simp [TableTreeInv] at hinv
      | leaf _ entries =>
          simp only [TableTreeInv] at hinv
          exact tableLeaf_keys_in_bounds hinv
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          TableCellsInv lo hi h cells r →
          ∀ e ∈ AbsTableCells cells ++ AbsTable r, tableKeyInBounds lo hi e.1 = true := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv
            simp only [TableCellsInv, AbsTableCells, List.nil_append] at hinv ⊢
            exact ih r lo hi hinv
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi hinv e he
            simp only [TableCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [AbsTableCells, List.append_assoc, List.mem_append] at he
            rcases he with hec | her
            · have hc := ih c lo (some k) hinvC e hec
              cases hi with
              | none =>
                  simp only [tableKeyInBounds, Bool.and_eq_true] at hc ⊢
                  exact ⟨hc.1, trivial⟩
              | some u =>
                  simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne] at hkb hc ⊢
                  refine ⟨hc.1, ?_⟩
                  intro hgt
                  have huk : compareRowid u e.1 = .lt :=
                    (ordering_gt_iff_lt compareRowid_lawful e.1 u).mp hgt
                  cases hku : compareRowid k u with
                  | gt => exact hkb.2 hku
                  | lt =>
                      cases hek : compareRowid e.1 k with
                      | gt => exact hc.2 hek
                      | lt =>
                          have h1 := compareRowid_lawful.trans_lt e.1 k u hek hku
                          have h2 := compareRowid_lawful.trans_lt u e.1 u huk h1
                          have h3 := compareRowid_lawful.refl u
                          rw [h2] at h3; contradiction
                      | eq =>
                          have h1 := compareRowid_lawful.lt_of_eq_of_lt e.1 k u hek hku
                          have h2 := compareRowid_lawful.trans_lt u e.1 u huk h1
                          have h3 := compareRowid_lawful.refl u
                          rw [h2] at h3; contradiction
                  | eq =>
                      cases hek : compareRowid e.1 k with
                      | gt => exact hc.2 hek
                      | lt =>
                          have h1 := compareRowid_lawful.lt_of_lt_of_eq e.1 k u hek hku
                          have h2 := compareRowid_lawful.trans_lt u e.1 u huk h1
                          have h3 := compareRowid_lawful.refl u
                          rw [h2] at h3; contradiction
                      | eq =>
                          have h1 := compareRowid_lawful.trans_eq e.1 k u hek hku
                          have h2 := compareRowid_lawful.lt_of_lt_of_eq u e.1 u huk h1
                          have h3 := compareRowid_lawful.refl u
                          rw [h2] at h3; contradiction
            · exact tableKeyInBounds_weaken_lo hkb
                (ihRest r (some k) hi hinvR e (by simpa [List.mem_append] using her))
      intro t lo hi hinv
      cases t with
      | leaf _ _ => simp [TableTreeInv] at hinv
      | interior _ cells r =>
          simp only [TableTreeInv] at hinv
          exact ihCells cells r lo hi hinv

theorem indexKeyInBounds_weaken_lo {lo hi : Option IndexKey} {a k : IndexKey}
    (ha : indexKeyInBounds lo hi a = true)
    (hk : indexKeyInBounds (some a) hi k = true) :
    indexKeyInBounds lo hi k = true := by
  cases lo with
  | none =>
      simp only [indexKeyInBounds, Bool.and_eq_true] at hk ⊢
      exact ⟨trivial, hk.2⟩
  | some l =>
      simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at ha hk ⊢
      refine ⟨?_, hk.2⟩
      have hla := (ordering_gt_iff_lt compareRecordBinary_lawful a l).mp ha.1
      have hak := (ordering_gt_iff_lt compareRecordBinary_lawful k a).mp hk.1
      exact (ordering_gt_iff_lt compareRecordBinary_lawful k l).mpr
        (compareRecordBinary_lawful.trans_lt l a k hla hak)

theorem indexLeaf_keys_in_bounds {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) :
    ∀ k ∈ entries, indexKeyInBounds lo hi k = true := by
  induction entries generalizing lo with
  | nil => intro _ h; cases h
  | cons k rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact hv.1
      · exact indexKeyInBounds_weaken_lo hv.1 (ih hv.2 x hrest)

theorem absIndex_keys_in_bounds :
    ∀ h t lo hi, IndexTreeInv lo hi h t →
      ∀ e ∈ AbsIndex t, indexKeyInBounds lo hi e.1 = true := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv
      cases t with
      | interior _ _ _ => simp [IndexTreeInv] at hinv
      | leaf _ entries =>
          simp only [IndexTreeInv] at hinv
          intro e he
          simp only [AbsIndex, List.mem_map] at he
          rcases he with ⟨k, hk, rfl⟩
          exact indexLeaf_keys_in_bounds hinv k hk
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          IndexCellsInv lo hi h cells r →
          ∀ e ∈ AbsIndexCells cells ++ AbsIndex r, indexKeyInBounds lo hi e.1 = true := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv
            simp only [IndexCellsInv, AbsIndexCells, List.nil_append] at hinv ⊢
            exact ih r lo hi hinv
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi hinv e he
            simp only [IndexCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [AbsIndexCells, List.append_assoc, List.mem_append, List.mem_singleton] at he
            rcases he with hec | rfl | her
            · have hc := ih c lo (some k) hinvC e hec
              cases hi with
              | none =>
                  simp only [indexKeyInBounds, Bool.and_eq_true] at hc ⊢
                  exact ⟨hc.1, trivial⟩
              | some u =>
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hkb hc ⊢
                  exact ⟨hc.1, compareRecordBinary_lawful.trans_lt e.1 k u hc.2 hkb.2⟩
            · exact hkb
            · exact indexKeyInBounds_weaken_lo hkb
                (ihRest r (some k) hi hinvR e (by simpa [List.mem_append] using her))
      intro t lo hi hinv
      cases t with
      | leaf _ _ => simp [IndexTreeInv] at hinv
      | interior _ cells r =>
          simp only [IndexTreeInv] at hinv
          exact ihCells cells r lo hi hinv

/-! ### 1. Table Point-Lookup Refinement (`lookup_table_refines`) -/

private theorem lookupTableLeaf_refines {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) (target : RowId) :
    lookupTableLeaf target entries = OrderedMap.lookup compareRowid entries target := by
  induction entries generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, v⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [lookupTableLeaf, OrderedMap.lookup]
      cases hcmp : compareRowid target k with
      | eq => simp
      | gt =>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact ih hv.2
      | lt =>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          symm
          apply orderedMap_lookup_none_of_all_ne
          intro e he heq
          have hb := tableLeaf_keys_in_bounds hv.2 e he
          simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
          have hke := (ordering_gt_iff_lt compareRowid_lawful e.1 k).mp hb.1
          have hte := compareRowid_lawful.trans_lt target k e.1 hcmp hke
          rw [heq] at hte; contradiction

/-- Point lookup on a valid `TableTree` refines `OrderedMap.lookup` on `AbsTable`. -/
theorem lookup_table_refines :
    ∀ h t lo hi, TableTreeInv lo hi h t →
      ∀ target, lookupTable t target = OrderedMap.lookup compareRowid (AbsTable t) target := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv target
      cases t with
      | interior _ _ _ => simp [TableTreeInv] at hinv
      | leaf _ entries =>
          simp only [TableTreeInv] at hinv
          simp only [lookupTable, AbsTable]
          exact lookupTableLeaf_refines hinv target
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          TableCellsInv lo hi h cells r →
          ∀ target, lookupTableCells cells r target =
            OrderedMap.lookup compareRowid (AbsTableCells cells ++ AbsTable r) target := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv target
            simp only [TableCellsInv, AbsTableCells, List.nil_append, lookupTableCells] at hinv ⊢
            exact ih r lo hi hinv target
        | cons hd rest ihRest =>
            rcases hd with ⟨c, sep⟩
            intro r lo hi hinv target
            simp only [TableCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [lookupTableCells, AbsTableCells, List.append_assoc]
            rw [orderedMap_lookup_append]
            cases hcmp : compareRowid target sep with
            | gt =>
                have hnone : OrderedMap.lookup compareRowid (AbsTable c) target = none := by
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb := absTable_keys_in_bounds h c lo (some sep) hinvC e he
                  simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne] at hb
                  have hst := (ordering_gt_iff_lt compareRowid_lawful target sep).mp hcmp
                  have hse := compareRowid_lawful.lt_of_lt_of_eq sep target e.1 hst heq
                  exact hb.2 ((ordering_gt_iff_lt compareRowid_lawful e.1 sep).mpr hse)
                rw [hnone]
                exact ihRest r (some sep) hi hinvR target
            | lt =>
                have hnoneR : OrderedMap.lookup compareRowid
                    (AbsTableCells rest ++ AbsTable r) target = none := by
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb : tableKeyInBounds (some sep) hi e.1 = true :=
                    absTable_keys_in_bounds (h + 1) (.interior 0 rest r) (some sep) hi
                      (by simpa [TableTreeInv] using hinvR) e he
                  simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have hse := (ordering_gt_iff_lt compareRowid_lawful e.1 sep).mp hb.1
                  have hte := compareRowid_lawful.trans_lt target sep e.1 hcmp hse
                  rw [heq] at hte; contradiction
                rw [ih c lo (some sep) hinvC target]
                cases OrderedMap.lookup compareRowid (AbsTable c) target with
                | some v => rfl
                | none => exact hnoneR.symm
            | eq =>
                have hnoneR : OrderedMap.lookup compareRowid
                    (AbsTableCells rest ++ AbsTable r) target = none := by
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb : tableKeyInBounds (some sep) hi e.1 = true :=
                    absTable_keys_in_bounds (h + 1) (.interior 0 rest r) (some sep) hi
                      (by simpa [TableTreeInv] using hinvR) e he
                  simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have hse := (ordering_gt_iff_lt compareRowid_lawful e.1 sep).mp hb.1
                  have hte := compareRowid_lawful.lt_of_eq_of_lt target sep e.1 hcmp hse
                  rw [heq] at hte; contradiction
                rw [ih c lo (some sep) hinvC target]
                cases OrderedMap.lookup compareRowid (AbsTable c) target with
                | some v => rfl
                | none => exact hnoneR.symm
      intro t lo hi hinv target
      cases t with
      | leaf _ _ => simp [TableTreeInv] at hinv
      | interior _ cells r =>
          simp only [TableTreeInv] at hinv
          simp only [lookupTable, AbsTable]
          exact ihCells cells r lo hi hinv target

/-! ### 2. Index Point-Lookup Refinement (`lookup_index_refines`) -/

private theorem lookupIndexLeaf_refines {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) (target : IndexKey) :
    lookupIndexLeaf target entries =
      OrderedMap.lookup compareRecordBinary (entries.map (fun k => (k, ()))) target := by
  induction entries generalizing lo with
  | nil => rfl
  | cons k rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [lookupIndexLeaf, List.map_cons, OrderedMap.lookup]
      cases hcmp : compareRecordBinary target k with
      | eq => simp
      | gt =>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          exact ih hv.2
      | lt =>
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          symm
          apply orderedMap_lookup_none_of_all_ne
          intro e he heq
          simp only [List.mem_map] at he
          rcases he with ⟨ek, hek, rfl⟩
          have hb := indexLeaf_keys_in_bounds hv.2 ek hek
          simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
          have hke := (ordering_gt_iff_lt compareRecordBinary_lawful ek k).mp hb.1
          have hte := compareRecordBinary_lawful.trans_lt target k ek hcmp hke
          rw [heq] at hte; contradiction

/-- Point lookup on a valid `IndexTree` refines `OrderedMap.lookup` on `AbsIndex`. -/
theorem lookup_index_refines :
    ∀ h t lo hi, IndexTreeInv lo hi h t →
      ∀ target, lookupIndex t target =
        OrderedMap.lookup compareRecordBinary (AbsIndex t) target := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv target
      cases t with
      | interior _ _ _ => simp [IndexTreeInv] at hinv
      | leaf _ entries =>
          simp only [IndexTreeInv] at hinv
          simp only [lookupIndex, AbsIndex]
          exact lookupIndexLeaf_refines hinv target
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          IndexCellsInv lo hi h cells r →
          ∀ target, lookupIndexCells cells r target =
            OrderedMap.lookup compareRecordBinary (AbsIndexCells cells ++ AbsIndex r) target := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv target
            simp only [IndexCellsInv, AbsIndexCells, List.nil_append, lookupIndexCells] at hinv ⊢
            exact ih r lo hi hinv target
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi hinv target
            simp only [IndexCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [lookupIndexCells, AbsIndexCells, List.append_assoc]
            rw [orderedMap_lookup_append]
            cases hcmp : compareRecordBinary target k with
            | eq =>
                have hnoneC : OrderedMap.lookup compareRecordBinary (AbsIndex c) target = none := by
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb := absIndex_keys_in_bounds h c lo (some k) hinvC e he
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have h1 : compareRecordBinary e.1 k = .lt := hb.2
                  have h2 : compareRecordBinary e.1 target = .eq :=
                    (ordering_eq_comm compareRecordBinary_lawful target e.1).mp heq
                  have h3 := compareRecordBinary_lawful.trans_eq e.1 target k h2 hcmp
                  rw [h3] at h1; contradiction
                rw [hnoneC]
                simp [OrderedMap.lookup, hcmp]
            | lt =>
                have hnoneR : OrderedMap.lookup compareRecordBinary
                    ((k, ()) :: (AbsIndexCells rest ++ AbsIndex r)) target = none := by
                  simp only [OrderedMap.lookup, hcmp, beq_iff_eq, reduceCtorEq, ↓reduceIte]
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb : indexKeyInBounds (some k) hi e.1 = true :=
                    absIndex_keys_in_bounds (h + 1) (.interior 0 rest r) (some k) hi
                      (by simpa [IndexTreeInv] using hinvR) e he
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have hke := (ordering_gt_iff_lt compareRecordBinary_lawful e.1 k).mp hb.1
                  have hte := compareRecordBinary_lawful.trans_lt target k e.1 hcmp hke
                  rw [heq] at hte; contradiction
                rw [ih c lo (some k) hinvC target]
                cases OrderedMap.lookup compareRecordBinary (AbsIndex c) target with
                | some v => rfl
                | none =>
                    simpa [List.singleton_append] using hnoneR.symm
            | gt =>
                have hnoneC : OrderedMap.lookup compareRecordBinary (AbsIndex c) target = none := by
                  apply orderedMap_lookup_none_of_all_ne
                  intro e he heq
                  have hb := absIndex_keys_in_bounds h c lo (some k) hinvC e he
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have hkt := (ordering_gt_iff_lt compareRecordBinary_lawful target k).mp hcmp
                  have h1 := compareRecordBinary_lawful.trans_lt e.1 k target hb.2 hkt
                  have h2 := (ordering_eq_comm compareRecordBinary_lawful target e.1).mp heq
                  rw [h2] at h1; contradiction
                rw [hnoneC]
                simp only [List.singleton_append, OrderedMap.lookup, hcmp, beq_iff_eq,
                  reduceCtorEq, ↓reduceIte]
                exact ihRest r (some k) hi hinvR target
      intro t lo hi hinv target
      cases t with
      | leaf _ _ => simp [IndexTreeInv] at hinv
      | interior _ cells r =>
          simp only [IndexTreeInv] at hinv
          simp only [lookupIndex, AbsIndex]
          exact ihCells cells r lo hi hinv target

end VSqlite.Proofs.BTree
