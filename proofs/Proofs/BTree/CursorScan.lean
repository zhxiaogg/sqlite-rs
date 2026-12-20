/-
  Kernel-checked Lean 4 proofs of ordered range-scan refinement and cursor
  termination bounds (Phase 2.4):
  - `scan_table_refines`
  - `scan_index_refines`
  - `scan_refines`
  - `cursor_termination_bound` (`nextSteps ≤ tree.height + 1`)
-/
import Specs.BTree.Cursor
import Proofs.BTree.CursorLookup

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Monotonicity of `satisfiesLower` and `satisfiesUpper` -/

private theorem not_satisfiesLower_of_le {K : Type} {cmp : K → K → Ordering}
    (h : LawfulTotalOrder cmp) {lo : KeyBound K} {a b : K}
    (hle : cmp a b ≠ .gt)
    (hnb : satisfiesLower cmp lo b = false) :
    satisfiesLower cmp lo a = false := by
  cases lo with
  | unbounded => simp [satisfiesLower] at hnb
  | included bound =>
      simp only [satisfiesLower, bne_eq_false_iff_eq] at hnb ⊢
      cases hab : cmp a b with
      | gt => exact absurd hab hle
      | lt => exact h.trans_lt a b bound hab hnb
      | eq => exact h.lt_of_eq_of_lt a b bound hab hnb
  | excluded bound =>
      simp only [satisfiesLower, beq_eq_false_iff_ne] at hnb ⊢
      intro hgt
      have hba : cmp bound a = .lt := (ordering_gt_iff_lt h a bound).mp hgt
      cases hab : cmp a b with
      | gt => exact absurd hab hle
      | lt =>
          have hbb := h.trans_lt bound a b hba hab
          exact hnb ((ordering_gt_iff_lt h b bound).mpr hbb)
      | eq =>
          have hbb := h.lt_of_lt_of_eq bound a b hba hab
          exact hnb ((ordering_gt_iff_lt h b bound).mpr hbb)

private theorem not_satisfiesUpper_of_gt {K : Type} {cmp : K → K → Ordering}
    (h : LawfulTotalOrder cmp) {hi : KeyBound K} {a b : K}
    (hgt : cmp a b = .gt)
    (hnb : satisfiesUpper cmp hi b = false) :
    satisfiesUpper cmp hi a = false := by
  have hba : cmp b a = .lt := (ordering_gt_iff_lt h a b).mp hgt
  cases hi with
  | unbounded => simp [satisfiesUpper] at hnb
  | included bound =>
      simp only [satisfiesUpper, bne_eq_false_iff_eq] at hnb ⊢
      have hboundb : cmp bound b = .lt := (ordering_gt_iff_lt h b bound).mp hnb
      exact (ordering_gt_iff_lt h a bound).mpr (h.trans_lt bound b a hboundb hba)
  | excluded bound =>
      simp only [satisfiesUpper, beq_eq_false_iff_ne] at hnb ⊢
      intro halt
      cases hbb : cmp b bound with
      | lt => exact hnb hbb
      | eq =>
          have h2 := h.lt_of_eq_of_lt bound b a ((ordering_eq_comm h b bound).mp hbb) hba
          have h3 := h.trans_lt a bound a halt h2
          have h4 := h.refl a
          rw [h3] at h4; contradiction
      | gt =>
          have h1 : cmp bound b = .lt := (ordering_gt_iff_lt h b bound).mp hbb
          have h2 := h.trans_lt bound b a h1 hba
          have h3 := h.trans_lt a bound a halt h2
          have h4 := h.refl a
          rw [h3] at h4; contradiction

private theorem orderedMap_range_append {K V : Type} (cmp : K → K → Ordering)
    (m1 m2 : OrderedMap K V) (lo hi : KeyBound K) :
    OrderedMap.range cmp (m1 ++ m2) lo hi =
      OrderedMap.range cmp m1 lo hi ++ OrderedMap.range cmp m2 lo hi := by
  simp [OrderedMap.range, List.filter_append]

private theorem orderedMap_range_nil_of_all_false {K V : Type} (cmp : K → K → Ordering)
    (m : OrderedMap K V) (lo hi : KeyBound K)
    (hfalse : ∀ e ∈ m, inRange cmp lo hi e.1 = false) :
    OrderedMap.range cmp m lo hi = [] := by
  induction m with
  | nil => rfl
  | cons hd rest ih =>
      simp only [OrderedMap.range, List.filter_cons]
      have h1 := hfalse hd (List.mem_cons_self ..)
      rw [h1]
      exact ih (fun e he => hfalse e (List.mem_cons_of_mem _ he))

/-! ### 1. Table Range-Scan Refinement (`scan_table_refines`) -/

private theorem scanTableLeaf_refines {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) (rlo rhi : KeyBound RowId) :
    scanTableLeaf rlo rhi entries = OrderedMap.range compareRowid entries rlo rhi := by
  induction entries generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨k, v⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [scanTableLeaf, OrderedMap.range, List.filter_cons, inRange]
      cases hup : satisfiesUpper compareRowid rhi k with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.and_false]
          symm
          apply orderedMap_range_nil_of_all_false
          intro e he
          have hb := tableLeaf_keys_in_bounds hv.2 e he
          simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
          have hupE := not_satisfiesUpper_of_gt compareRowid_lawful hb.1 hup
          simp [inRange, hupE]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          cases hlo : satisfiesLower compareRowid rlo k with
          | true =>
              simp only [↓reduceIte]
              exact congrArg (fun tl => (k, v) :: tl) (ih hv.2)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih hv.2

/-- Pruned range scan on a valid `TableTree` refines `OrderedMap.range` on `AbsTable`. -/
theorem scan_table_refines :
    ∀ h t lo hi, TableTreeInv lo hi h t →
      ∀ rlo rhi, scanTable rlo rhi t = OrderedMap.range compareRowid (AbsTable t) rlo rhi := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv rlo rhi
      cases t with
      | interior _ _ _ => simp [TableTreeInv] at hinv
      | leaf _ entries =>
          simp only [TableTreeInv] at hinv
          simp only [scanTable, AbsTable]
          exact scanTableLeaf_refines hinv rlo rhi
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          TableCellsInv lo hi h cells r →
          ∀ rlo rhi, scanTableCells rlo rhi cells r =
            OrderedMap.range compareRowid (AbsTableCells cells ++ AbsTable r) rlo rhi := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv rlo rhi
            simp only [TableCellsInv, AbsTableCells, List.nil_append, scanTableCells] at hinv ⊢
            exact ih r lo hi hinv rlo rhi
        | cons hd rest ihRest =>
            rcases hd with ⟨c, sep⟩
            intro r lo hi hinv rlo rhi
            simp only [TableCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [scanTableCells, AbsTableCells, List.append_assoc]
            rw [orderedMap_range_append]
            cases hlo : satisfiesLower compareRowid rlo sep with
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                have hnilC : OrderedMap.range compareRowid (AbsTable c) rlo rhi = [] := by
                  apply orderedMap_range_nil_of_all_false
                  intro e he
                  have hb := absTable_keys_in_bounds h c lo (some sep) hinvC e he
                  simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne] at hb
                  have hloE := not_satisfiesLower_of_le compareRowid_lawful hb.2 hlo
                  simp [inRange, hloE]
                rw [hnilC, List.nil_append]
                exact ihRest r (some sep) hi hinvR rlo rhi
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hup : satisfiesUpper compareRowid rhi sep with
                | false =>
                    simp only [Bool.not_false, ↓reduceIte]
                    have hnilR : OrderedMap.range compareRowid
                        (AbsTableCells rest ++ AbsTable r) rlo rhi = [] := by
                      apply orderedMap_range_nil_of_all_false
                      intro e he
                      have hb : tableKeyInBounds (some sep) hi e.1 = true :=
                        absTable_keys_in_bounds (h + 1) (.interior 0 rest r) (some sep) hi
                          (by simpa [TableTreeInv] using hinvR) e he
                      simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                      have hupE := not_satisfiesUpper_of_gt compareRowid_lawful hb.1 hup
                      simp [inRange, hupE]
                    rw [hnilR, List.append_nil]
                    exact ih c lo (some sep) hinvC rlo rhi
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [ih c lo (some sep) hinvC rlo rhi, ihRest r (some sep) hi hinvR rlo rhi]
      intro t lo hi hinv rlo rhi
      cases t with
      | leaf _ _ => simp [TableTreeInv] at hinv
      | interior _ cells r =>
          simp only [TableTreeInv] at hinv
          simp only [scanTable, AbsTable]
          exact ihCells cells r lo hi hinv rlo rhi

/-! ### 2. Index Range-Scan Refinement (`scan_index_refines`) -/

private theorem scanIndexLeaf_refines {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) (rlo rhi : KeyBound IndexKey) :
    scanIndexLeaf rlo rhi entries =
      OrderedMap.range compareRecordBinary (entries.map (fun k => (k, ()))) rlo rhi := by
  induction entries generalizing lo with
  | nil => rfl
  | cons k rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [scanIndexLeaf, List.map_cons, OrderedMap.range, List.filter_cons, inRange]
      cases hup : satisfiesUpper compareRecordBinary rhi k with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.and_false]
          symm
          apply orderedMap_range_nil_of_all_false
          intro e he
          simp only [List.mem_map] at he
          rcases he with ⟨ek, hek, rfl⟩
          have hb := indexLeaf_keys_in_bounds hv.2 ek hek
          simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
          have hupE := not_satisfiesUpper_of_gt compareRecordBinary_lawful hb.1 hup
          simp [inRange, hupE]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
          cases hlo : satisfiesLower compareRecordBinary rlo k with
          | true =>
              simp only [↓reduceIte]
              exact congrArg (fun tl => (k, ()) :: tl) (ih hv.2)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih hv.2

/-- Pruned range scan on a valid `IndexTree` refines `OrderedMap.range` on `AbsIndex`. -/
theorem scan_index_refines :
    ∀ h t lo hi, IndexTreeInv lo hi h t →
      ∀ rlo rhi, scanIndex rlo rhi t =
        OrderedMap.range compareRecordBinary (AbsIndex t) rlo rhi := by
  intro h
  induction h with
  | zero =>
      intro t lo hi hinv rlo rhi
      cases t with
      | interior _ _ _ => simp [IndexTreeInv] at hinv
      | leaf _ entries =>
          simp only [IndexTreeInv] at hinv
          simp only [scanIndex, AbsIndex]
          exact scanIndexLeaf_refines hinv rlo rhi
  | succ h ih =>
      have ihCells : ∀ cells r lo hi,
          IndexCellsInv lo hi h cells r →
          ∀ rlo rhi, scanIndexCells rlo rhi cells r =
            OrderedMap.range compareRecordBinary (AbsIndexCells cells ++ AbsIndex r) rlo rhi := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi hinv rlo rhi
            simp only [IndexCellsInv, AbsIndexCells, List.nil_append, scanIndexCells] at hinv ⊢
            exact ih r lo hi hinv rlo rhi
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi hinv rlo rhi
            simp only [IndexCellsInv] at hinv
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            simp only [scanIndexCells, AbsIndexCells, List.append_assoc]
            rw [orderedMap_range_append, orderedMap_range_append]
            cases hlo : satisfiesLower compareRecordBinary rlo k with
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                have hnilC : OrderedMap.range compareRecordBinary (AbsIndex c) rlo rhi = [] := by
                  apply orderedMap_range_nil_of_all_false
                  intro e he
                  have hb := absIndex_keys_in_bounds h c lo (some k) hinvC e he
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                  have hne : compareRecordBinary e.1 k ≠ .gt := by
                    rw [hb.2]; decide
                  have hloE := not_satisfiesLower_of_le compareRecordBinary_lawful hne hlo
                  simp [inRange, hloE]
                have hnilK : OrderedMap.range compareRecordBinary [(k, ())] rlo rhi = [] := by
                  simp [OrderedMap.range, inRange, hlo]
                rw [hnilC, hnilK, List.nil_append, List.nil_append]
                exact ihRest r (some k) hi hinvR rlo rhi
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hup : satisfiesUpper compareRecordBinary rhi k with
                | false =>
                    simp only [Bool.not_false, ↓reduceIte]
                    have hnilK : OrderedMap.range compareRecordBinary [(k, ())] rlo rhi = [] := by
                      simp [OrderedMap.range, inRange, hup]
                    have hnilR : OrderedMap.range compareRecordBinary
                        (AbsIndexCells rest ++ AbsIndex r) rlo rhi = [] := by
                      apply orderedMap_range_nil_of_all_false
                      intro e he
                      have hb : indexKeyInBounds (some k) hi e.1 = true :=
                        absIndex_keys_in_bounds (h + 1) (.interior 0 rest r) (some k) hi
                          (by simpa [IndexTreeInv] using hinvR) e he
                      simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hb
                      have hupE := not_satisfiesUpper_of_gt compareRecordBinary_lawful hb.1 hup
                      simp [inRange, hupE]
                    rw [hnilK, hnilR, List.append_nil, List.append_nil]
                    exact ih c lo (some k) hinvC rlo rhi
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hK : OrderedMap.range compareRecordBinary [(k, ())] rlo rhi = [(k, ())] := by
                      simp [OrderedMap.range, inRange, hlo, hup]
                    rw [ih c lo (some k) hinvC rlo rhi, hK, ihRest r (some k) hi hinvR rlo rhi]
      intro t lo hi hinv rlo rhi
      cases t with
      | leaf _ _ => simp [IndexTreeInv] at hinv
      | interior _ cells r =>
          simp only [IndexTreeInv] at hinv
          simp only [scanIndex, AbsIndex]
          exact ihCells cells r lo hi hinv rlo rhi

/-- Combined range-scan refinement theorem for both Table B+Trees and Index B-Trees. -/
theorem scan_refines :
    (∀ h t lo hi, TableTreeInv lo hi h t →
      ∀ rlo rhi, scanTable rlo rhi t = OrderedMap.range compareRowid (AbsTable t) rlo rhi) ∧
    (∀ h t lo hi, IndexTreeInv lo hi h t →
      ∀ rlo rhi, scanIndex rlo rhi t =
        OrderedMap.range compareRecordBinary (AbsIndex t) rlo rhi) :=
  ⟨scan_table_refines, scan_index_refines⟩

/-! ### 3. Cursor Termination Bound (`nextSteps ≤ tree.height + 1`) -/

private theorem climbAncestors_steps_le (stack : List CursorStackFrame) :
    (climbAncestors stack).2 ≤ stack.length := by
  induction stack with
  | nil => simp [climbAncestors]
  | cons frame rest ih =>
      simp only [climbAncestors, List.length_cons]
      cases frame.remainingChildren with
      | nil =>
          simp only
          omega
      | cons _ _ =>
          simp only
          omega

/-- Any `TableCursor` whose ancestor stack depth is bounded by `tree.height`
    completes `stepNext` in at most `tree.height + 1` stack transitions. -/
theorem cursor_termination_bound (tree : TableTree) (cur : TableCursor)
    (hdepth : cur.ancestors.length ≤ tree.height) :
    cur.nextSteps ≤ tree.height + 1 := by
  unfold TableCursor.nextSteps TableCursor.stepNext
  cases cur.leafEntries with
  | nil =>
      have hclimb := climbAncestors_steps_le cur.ancestors
      cases hres : climbAncestors cur.ancestors with
      | mk opt pops =>
          rw [hres] at hclimb
          cases opt with
          | none =>
              simp only
              omega
          | some pair =>
              rcases pair with ⟨nextChild, stack'⟩
              simp only
              omega
  | cons _ tail =>
      cases tail with
      | nil =>
          have hclimb := climbAncestors_steps_le cur.ancestors
          cases hres : climbAncestors cur.ancestors with
          | mk opt pops =>
              rw [hres] at hclimb
              cases opt with
              | none =>
                  simp only
                  omega
              | some pair =>
                  rcases pair with ⟨nextChild, stack'⟩
                  simp only
                  omega
      | cons _ _ =>
          simp only
          omega

end VSqlite.Proofs.BTree
