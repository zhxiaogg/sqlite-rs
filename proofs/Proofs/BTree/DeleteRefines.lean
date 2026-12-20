/-
  Kernel-checked Lean 4 top-level theorems for Phase 2.6 (Table & Index B-Tree
  Deletion, Rebalancing/Merges, Root Shrinkage, Reclamation & Rollback Error
  Atomicity — Module 5 of 5):
  1. `delete_refines_ordered_map` (`table_delete_refines_ordered_map`, `index_delete_refines_ordered_map`)
  2. `delete_preserves_structure` (`table_delete_preserves_structure`, `index_delete_preserves_structure`)
  3. `rebalance_preserves_map` (`table_rebalance_preserves_map`, `index_rebalance_preserves_map`)
  4. `root_shrink_correct` (`table_root_shrink_correct`, `index_root_shrink_correct`)
  5. `reclaim_no_leak_or_double_free`
  6. `delete_corrupt_or_error_atomic`

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteTable
import Proofs.BTree.DeleteIndex

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 0. Trivial `pageCount` Conservation Lemmas -/

private theorem rebalanceTablePair_pageCount (cap minFill : Nat) (l : TableTree) (sep : RowId)
    (r : TableTree) (st : OwnershipState) :
    match rebalanceTablePair cap minFill l sep r st with
    | .merged _ st' => st'.pageCount = st.pageCount
    | .pair _ _ _ st' => st'.pageCount = st.pageCount := by
  cases l with
  | leaf pL eL =>
      cases r with
      | leaf pR eR =>
          simp only [rebalanceTablePair]
          by_cases h1 : (eL ++ eR).length ≤ cap
          · simp only [h1, ↓reduceIte, ownFree]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : eL.length < minFill ∨ eR.length < minFill <;> simp [h2]
      | interior _ _ _ => rfl
  | interior pL cL rL =>
      cases r with
      | leaf _ _ => rfl
      | interior pR cR rR =>
          simp only [rebalanceTablePair]
          by_cases h0 : tableSepStrict cL sep = true
          · simp only [h0, ↓reduceIte]
            by_cases h1 : (cL ++ [(rL, sep)] ++ cR).length ≤ cap
            · simp only [h1, ↓reduceIte, ownFree]
            · simp only [h1, ↓reduceIte]
              by_cases h2 : cL.length < minFill ∨ cR.length < minFill <;> simp [h2]
          · simp [h0]

private theorem shrinkTableRoot_pageCount (t : TableTree) (st : OwnershipState) :
    (shrinkTableRoot t st).2.1.pageCount = st.pageCount := by
  cases t with
  | leaf _ _ => rfl
  | interior _ cs _ => cases cs <;> rfl

mutual
  private theorem deleteTableGo_pageCount (cap minFill : Nat) (t : TableTree)
      (st : OwnershipState) (k : RowId) :
      (deleteTableGo cap minFill t st k).2.pageCount = st.pageCount := by
    match t with
    | .leaf _ _ => simp [deleteTableGo]
    | .interior _ cells r =>
        simp only [deleteTableGo]
        exact deleteTableCells_pageCount cap minFill cells r st k
  termination_by sizeOf t

  private theorem deleteTableCells_pageCount (cap minFill : Nat)
      (cells : List (TableTree × RowId)) (r : TableTree) (st : OwnershipState) (k : RowId) :
      (deleteTableCells cap minFill cells r st k).2.2.pageCount = st.pageCount := by
    match cells with
    | [] =>
        simp only [deleteTableCells]
        exact deleteTableGo_pageCount cap minFill r st k
    | [(c, ck)] =>
        simp only [deleteTableCells]
        split
        · have h1 := deleteTableGo_pageCount cap minFill c st k
          generalize hC : deleteTableGo cap minFill c st k = res at h1 ⊢
          rcases res with ⟨c', st'⟩
          have h2 := rebalanceTablePair_pageCount cap minFill c' ck r st'
          cases hR : rebalanceTablePair cap minFill c' ck r st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
        · have h1 := deleteTableGo_pageCount cap minFill r st k
          generalize hC : deleteTableGo cap minFill r st k = res at h1 ⊢
          rcases res with ⟨r', st'⟩
          have h2 := rebalanceTablePair_pageCount cap minFill c ck r' st'
          cases hR : rebalanceTablePair cap minFill c ck r' st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
    | (c, ck) :: (c2, ck2) :: rest =>
        simp only [deleteTableCells]
        split
        · have h1 := deleteTableGo_pageCount cap minFill c st k
          generalize hC : deleteTableGo cap minFill c st k = res at h1 ⊢
          rcases res with ⟨c', st'⟩
          have h2 := rebalanceTablePair_pageCount cap minFill c' ck c2 st'
          cases hR : rebalanceTablePair cap minFill c' ck c2 st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
        · exact deleteTableCells_pageCount cap minFill ((c2, ck2) :: rest) r st k
  termination_by sizeOf cells + sizeOf r
end

private theorem rebalanceIndexPair_pageCount (cap minFill : Nat) (l : IndexTree) (sep : IndexKey)
    (r : IndexTree) (st : OwnershipState) :
    match rebalanceIndexPair cap minFill l sep r st with
    | .merged _ st' => st'.pageCount = st.pageCount
    | .pair _ _ _ st' => st'.pageCount = st.pageCount := by
  cases l with
  | leaf pL eL =>
      cases r with
      | leaf pR eR =>
          simp only [rebalanceIndexPair]
          by_cases h1 : (eL ++ [sep] ++ eR).length ≤ cap
          · simp only [h1, ↓reduceIte, ownFree]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : eL.length < minFill ∨ eR.length < minFill <;> simp [h2]
      | interior _ _ _ => rfl
  | interior pL cL rL =>
      cases r with
      | leaf _ _ => rfl
      | interior pR cR rR =>
          simp only [rebalanceIndexPair]
          by_cases h1 : (cL ++ [(rL, sep)] ++ cR).length ≤ cap
          · simp only [h1, ↓reduceIte, ownFree]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : cL.length < minFill ∨ cR.length < minFill <;> simp [h2]

private theorem shrinkIndexRoot_pageCount (t : IndexTree) (st : OwnershipState) :
    (shrinkIndexRoot t st).2.1.pageCount = st.pageCount := by
  cases t with
  | leaf _ _ => rfl
  | interior _ cs _ => cases cs <;> rfl

mutual
  private theorem deleteIndexGo_pageCount (cap minFill : Nat) (t : IndexTree)
      (st : OwnershipState) (k : IndexKey) :
      (deleteIndexGo cap minFill t st k).2.pageCount = st.pageCount := by
    match t with
    | .leaf _ _ => simp [deleteIndexGo]
    | .interior _ cells r =>
        simp only [deleteIndexGo]
        exact deleteIndexCells_pageCount cap minFill cells r st k
  termination_by sizeOf t

  private theorem deleteIndexCells_pageCount (cap minFill : Nat)
      (cells : List (IndexTree × IndexKey)) (r : IndexTree) (st : OwnershipState) (k : IndexKey) :
      (deleteIndexCells cap minFill cells r st k).2.2.pageCount = st.pageCount := by
    match cells with
    | [] =>
        simp only [deleteIndexCells]
        exact deleteIndexGo_pageCount cap minFill r st k
    | [(c, ck)] =>
        simp only [deleteIndexCells]
        cases compareRecordBinary k ck with
        | eq =>
            cases extractMaxIndex c with
            | none => rfl
            | some pair =>
                have h2 := rebalanceIndexPair_pageCount cap minFill pair.2 pair.1 r st
                cases hR : rebalanceIndexPair cap minFill pair.2 pair.1 r st <;> simp [hR] at h2 ⊢ <;> exact h2
        | lt =>
            have h1 := deleteIndexGo_pageCount cap minFill c st k
            generalize hC : deleteIndexGo cap minFill c st k = res at h1 ⊢
            rcases res with ⟨c', st'⟩
            have h2 := rebalanceIndexPair_pageCount cap minFill c' ck r st'
            cases hR : rebalanceIndexPair cap minFill c' ck r st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
        | gt =>
            have h1 := deleteIndexGo_pageCount cap minFill r st k
            generalize hC : deleteIndexGo cap minFill r st k = res at h1 ⊢
            rcases res with ⟨r', st'⟩
            have h2 := rebalanceIndexPair_pageCount cap minFill c ck r' st'
            cases hR : rebalanceIndexPair cap minFill c ck r' st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
    | (c, ck) :: (c2, ck2) :: rest =>
        simp only [deleteIndexCells]
        cases compareRecordBinary k ck with
        | eq =>
            cases extractMaxIndex c with
            | none => rfl
            | some pair =>
                have h2 := rebalanceIndexPair_pageCount cap minFill pair.2 pair.1 c2 st
                cases hR : rebalanceIndexPair cap minFill pair.2 pair.1 c2 st <;> simp [hR] at h2 ⊢ <;> exact h2
        | lt =>
            have h1 := deleteIndexGo_pageCount cap minFill c st k
            generalize hC : deleteIndexGo cap minFill c st k = res at h1 ⊢
            rcases res with ⟨c', st'⟩
            have h2 := rebalanceIndexPair_pageCount cap minFill c' ck c2 st'
            cases hR : rebalanceIndexPair cap minFill c' ck c2 st' <;> rw [hR] at h2 <;> simpa using h2.trans h1
        | gt =>
            exact deleteIndexCells_pageCount cap minFill ((c2, ck2) :: rest) r st k
  termination_by sizeOf cells + sizeOf r
end

/-! ### 1. Core Bundled Table & Index Deletion Proofs -/

private theorem table_delete_core {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableDeleteStateInv s) (k : RowId) :
    let (t', own1, shrunk) := deleteTable cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRowid k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    let s' : TableInsertState := { tree := t', height := h', own := own2, overflow := ov' }
    AbsTable t' = OrderedMap.erase compareRowid k (AbsTable s.tree) ∧
    TableDeleteStateInv s' ∧
    t'.rootPage = s.tree.rootPage ∧
    own2.pageCount = s.own.pageCount ∧
    own2.reserved.length + own2.free.length = s.own.pageCount ∧
    Disjoint ovFreed own1.free := by
  rcases hInv with ⟨⟨hTree, hOwn, hSub, _hSort, _hBal, hAcyc, hOv⟩, _hDisjFO⟩
  have hGo := deleteTableGo_spec (minFill := minFill) hCap s.tree hTree hOwn hAcyc hSub (k := k)
  have hPcGo := deleteTableGo_pageCount cap minFill s.tree s.own k
  unfold deleteTable
  generalize hGCall : deleteTableGo cap minFill s.tree s.own k = res1 at hGo hPcGo ⊢
  rcases res1 with ⟨t1, st1⟩
  rcases hGo with ⟨hTree1, hAbs1, hOwn1, hNd1, hSub1, hInOld1, hResSub1, hOutIff1, hRoot1⟩
  have hSh := shrinkTableRoot_spec hTree1 hOwn1 hNd1 hSub1
  have hPcSh := shrinkTableRoot_pageCount t1 st1
  generalize hSCall : shrinkTableRoot t1 st1 = res2 at hSh hPcSh ⊢
  rcases res2 with ⟨t', own1, shrunk⟩
  rcases hSh with ⟨hTree', hAbs', hRoot', _hHShrunk, _hHStay, hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
  have hPop := popOverflowEntry_spec compareRowid k hOv
  generalize hPCall : popOverflowEntry compareRowid k s.overflow = res3 at hPop ⊢
  rcases res3 with ⟨ovFreed, ov'⟩
  rcases hPop with ⟨hOvFreedNd, hOvFreedSub, hOvFreedDisjT, hOvFreedDisjRem, hRemNd, hRemDisjT, hRemSub⟩
  have hOvFreedSubOwn1 : ∀ p, p ∈ ovFreed → p ∈ own1.reserved := by
    intro p hp
    have hpNotT : p ∉ s.tree.pages := fun hIn => hOvFreedDisjT p hIn hp
    have hpNotT1 : p ∉ t1.pages := fun hIn => hpNotT (hInOld1 p hIn)
    rw [hOutIff' p hpNotT1, hOutIff1 p hpNotT]
    exact hOvFreedSub p hp
  have hFP := freePagesOwn_spec own1 ovFreed hOwn' hOvFreedNd hOvFreedSubOwn1
  rcases hFP with ⟨hOwn2, hPc2, hTot2, _hFreeLen2, hDisjFree, hRes2, _hFree2⟩
  have hSub2 : ∀ p, p ∈ t'.pages → p ∈ (freePagesOwn own1 ovFreed).reserved := by
    intro p hp
    have hpNotOv : p ∉ ovFreed := fun hIn => hOvFreedDisjT p (hInOld1 p (hInOld' p hp)) hIn
    exact (hRes2 p).mpr ⟨hpNotOv, hSub' p hp⟩
  have hOv2 : DisjointOverflow t'.pages (freePagesOwn own1 ovFreed).reserved ov' := by
    refine ⟨hRemNd, ?_, ?_⟩
    · intro p hpT hpRem
      exact hRemDisjT p (hInOld1 p (hInOld' p hpT)) hpRem
    · intro p hpRem
      have hpNotT : p ∉ s.tree.pages := fun hIn => hRemDisjT p hIn hpRem
      have hpNotT1 : p ∉ t1.pages := fun hIn => hpNotT (hInOld1 p hIn)
      have hpNotOv : p ∉ ovFreed := fun hIn => hOvFreedDisjRem p hIn hpRem
      exact (hRes2 p).mpr ⟨hpNotOv, (hOutIff' p hpNotT1).mpr ((hOutIff1 p hpNotT).mpr (hRemSub p hpRem))⟩
  have hPcEq : own1.pageCount = s.own.pageCount := hPcSh.trans hPcGo
  have hStateInv : TableStateInv ⟨t', if shrunk then s.height - 1 else s.height,
      freePagesOwn own1 ovFreed, ov'⟩ :=
    ⟨hTree', hOwn2, hSub2, tableTreeInv_sorted hTree', tableTreeInv_balanced hTree', hNd', hOv2⟩
  dsimp only
  rw [hSCall]
  dsimp only
  refine ⟨by rw [hAbs', hAbs1], ⟨hStateInv, disjointFreeAndOverflow_of_inv hOwn2 hSub2 hOv2⟩,
    by rw [hRoot', hRoot1], by rw [hPc2, hPcEq], by rw [hTot2, hPcEq], hDisjFree⟩

private theorem index_delete_core {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexDeleteStateInv s)
    (hNe : s.tree.height > 0 → IndexNonEmptyLeaves s.tree) (k : IndexKey) :
    let (t', own1, shrunk) := deleteIndex cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRecordBinary k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    let s' : IndexInsertState := { tree := t', height := h', own := own2, overflow := ov' }
    AbsIndex t' = OrderedMap.erase compareRecordBinary k (AbsIndex s.tree) ∧
    IndexDeleteStateInv s' ∧
    t'.rootPage = s.tree.rootPage ∧
    own2.pageCount = s.own.pageCount ∧
    own2.reserved.length + own2.free.length = s.own.pageCount ∧
    Disjoint ovFreed own1.free := by
  rcases hInv with ⟨⟨hTree, hOwn, hSub, _hSort, _hBal, hAcyc, hOv⟩, _hDisjFO⟩
  have hGo := deleteIndexGo_spec (minFill := minFill) hCap s.tree hTree hNe hOwn hAcyc hSub (k := k)
  have hPcGo := deleteIndexGo_pageCount cap minFill s.tree s.own k
  unfold deleteIndex
  generalize hGCall : deleteIndexGo cap minFill s.tree s.own k = res1 at hGo hPcGo ⊢
  rcases res1 with ⟨t1, st1⟩
  rcases hGo with ⟨hTree1, hAbs1, hOwn1, hNd1, hSub1, hInOld1, hResSub1, hOutIff1, hRoot1⟩
  have hSh := shrinkIndexRoot_spec hTree1 hOwn1 hNd1 hSub1
  have hPcSh := shrinkIndexRoot_pageCount t1 st1
  generalize hSCall : shrinkIndexRoot t1 st1 = res2 at hSh hPcSh ⊢
  rcases res2 with ⟨t', own1, shrunk⟩
  rcases hSh with ⟨hTree', hAbs', hRoot', _hHShrunk, _hHStay, hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
  have hPop := popOverflowEntry_spec compareRecordBinary k hOv
  generalize hPCall : popOverflowEntry compareRecordBinary k s.overflow = res3 at hPop ⊢
  rcases res3 with ⟨ovFreed, ov'⟩
  rcases hPop with ⟨hOvFreedNd, hOvFreedSub, hOvFreedDisjT, hOvFreedDisjRem, hRemNd, hRemDisjT, hRemSub⟩
  have hOvFreedSubOwn1 : ∀ p, p ∈ ovFreed → p ∈ own1.reserved := by
    intro p hp
    have hpNotT : p ∉ s.tree.pages := fun hIn => hOvFreedDisjT p hIn hp
    have hpNotT1 : p ∉ t1.pages := fun hIn => hpNotT (hInOld1 p hIn)
    rw [hOutIff' p hpNotT1, hOutIff1 p hpNotT]
    exact hOvFreedSub p hp
  have hFP := freePagesOwn_spec own1 ovFreed hOwn' hOvFreedNd hOvFreedSubOwn1
  rcases hFP with ⟨hOwn2, hPc2, hTot2, _hFreeLen2, hDisjFree, hRes2, _hFree2⟩
  have hSub2 : ∀ p, p ∈ t'.pages → p ∈ (freePagesOwn own1 ovFreed).reserved := by
    intro p hp
    have hpNotOv : p ∉ ovFreed := fun hIn => hOvFreedDisjT p (hInOld1 p (hInOld' p hp)) hIn
    exact (hRes2 p).mpr ⟨hpNotOv, hSub' p hp⟩
  have hOv2 : DisjointOverflow t'.pages (freePagesOwn own1 ovFreed).reserved ov' := by
    refine ⟨hRemNd, ?_, ?_⟩
    · intro p hpT hpRem
      exact hRemDisjT p (hInOld1 p (hInOld' p hpT)) hpRem
    · intro p hpRem
      have hpNotT : p ∉ s.tree.pages := fun hIn => hRemDisjT p hIn hpRem
      have hpNotT1 : p ∉ t1.pages := fun hIn => hpNotT (hInOld1 p hIn)
      have hpNotOv : p ∉ ovFreed := fun hIn => hOvFreedDisjRem p hIn hpRem
      exact (hRes2 p).mpr ⟨hpNotOv, (hOutIff' p hpNotT1).mpr ((hOutIff1 p hpNotT).mpr (hRemSub p hpRem))⟩
  have hPcEq : own1.pageCount = s.own.pageCount := hPcSh.trans hPcGo
  have hStateInv : IndexStateInv ⟨t', if shrunk then s.height - 1 else s.height,
      freePagesOwn own1 ovFreed, ov'⟩ :=
    ⟨hTree', hOwn2, hSub2, indexTreeInv_sorted hTree', indexTreeInv_balanced hTree', hNd', hOv2⟩
  dsimp only
  rw [hSCall]
  dsimp only
  refine ⟨by rw [hAbs', hAbs1], ⟨hStateInv, disjointFreeAndOverflow_of_inv hOwn2 hSub2 hOv2⟩,
    by rw [hRoot', hRoot1], by rw [hPc2, hPcEq], by rw [hTot2, hPcEq], hDisjFree⟩

/-! ### 2. All 6 Top-Level Named Phase 2.6 Theorems -/

/-- Theorem 1a (`delete_refines_ordered_map`, Table):
    `AbsTable tree' = OrderedMap.erase compareRowid k (AbsTable tree)`. -/
theorem table_delete_refines_ordered_map {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableDeleteStateInv s) (k : RowId) :
    AbsTable (deleteTable cap minFill s.tree s.own k).1 =
      OrderedMap.erase compareRowid k (AbsTable s.tree) :=
  (table_delete_core hCap s hInv k).1

/-- Theorem 1b (`delete_refines_ordered_map`, Index):
    `AbsIndex tree' = OrderedMap.erase compareRecordBinary k (AbsIndex tree)`. -/
theorem index_delete_refines_ordered_map {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexDeleteStateInv s)
    (hNe : s.tree.height > 0 → IndexNonEmptyLeaves s.tree) (k : IndexKey) :
    AbsIndex (deleteIndex cap minFill s.tree s.own k).1 =
      OrderedMap.erase compareRecordBinary k (AbsIndex s.tree) :=
  (index_delete_core hCap s hInv hNe k).1

/-- Theorem 2a (`delete_preserves_structure`, Table):
    Deletion + overflow reclamation preserves `TreeInv`, `OwnershipInv`, `SortedKeys`,
    `BalancedLeaves`, `AcyclicTree`, `DisjointFreeAndOverflow`, and root page ID. -/
theorem table_delete_preserves_structure {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableDeleteStateInv s) (k : RowId) :
    let (t', own1, shrunk) := deleteTable cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRowid k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    TableDeleteStateInv { tree := t', height := h', own := own2, overflow := ov' } ∧
    t'.rootPage = s.tree.rootPage :=
  ⟨(table_delete_core hCap s hInv k).2.1, (table_delete_core hCap s hInv k).2.2.1⟩

/-- Theorem 2b (`delete_preserves_structure`, Index):
    Deletion + overflow reclamation preserves all structural invariants and root page ID. -/
theorem index_delete_preserves_structure {cap minFill : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexDeleteStateInv s)
    (hNe : s.tree.height > 0 → IndexNonEmptyLeaves s.tree) (k : IndexKey) :
    let (t', own1, shrunk) := deleteIndex cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRecordBinary k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    IndexDeleteStateInv { tree := t', height := h', own := own2, overflow := ov' } ∧
    t'.rootPage = s.tree.rootPage :=
  ⟨(index_delete_core hCap s hInv hNe k).2.1, (index_delete_core hCap s hInv hNe k).2.2.1⟩

/-- Theorem 3a (`rebalance_preserves_map`, Table):
    Sibling merge and redistribution both preserve `AbsTable` identically. -/
theorem table_rebalance_preserves_map {cap minFill h : Nat} {lo hi : Option RowId}
    {l r : TableTree} {sep : RowId} {st : OwnershipState}
    (hCap : 2 ≤ cap)
    (hSep : tableKeyInBounds lo hi sep = true)
    (hL : TableTreeInv lo (some sep) h l)
    (hR : TableTreeInv (some sep) hi h r)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : (l.pages ++ r.pages).Nodup)
    (hSub : ∀ p, p ∈ l.pages ++ r.pages → p ∈ st.reserved) :
    match rebalanceTablePair cap minFill l sep r st with
    | .merged m _ => AbsTable m = AbsTable l ++ AbsTable r
    | .pair l' _ r' _ => AbsTable l' ++ AbsTable r' = AbsTable l ++ AbsTable r := by
  have hReb := rebalanceTablePair_spec (minFill := minFill) hCap hSep hL hR hOwn hNd hSub
  cases hRes : rebalanceTablePair cap minFill l sep r st with
  | merged m st' => rw [hRes] at hReb; exact hReb.2.1
  | pair l' sep' r' st' => rw [hRes] at hReb; exact hReb.2.2.2.2.1

/-- Theorem 3b (`rebalance_preserves_map`, Index):
    Sibling merge and redistribution both preserve `AbsIndex` identically. -/
theorem index_rebalance_preserves_map {cap minFill h : Nat} {lo hi : Option IndexKey}
    {l r : IndexTree} {sep : IndexKey} {st : OwnershipState}
    (hCap : 2 ≤ cap)
    (hSep : indexKeyInBounds lo hi sep = true)
    (hL : IndexTreeInv lo (some sep) h l)
    (hR : IndexTreeInv (some sep) hi h r)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : (l.pages ++ r.pages).Nodup)
    (hSub : ∀ p, p ∈ l.pages ++ r.pages → p ∈ st.reserved) :
    match rebalanceIndexPair cap minFill l sep r st with
    | .merged m _ => AbsIndex m = AbsIndex l ++ [(sep, ())] ++ AbsIndex r
    | .pair l' sep' r' _ =>
        AbsIndex l' ++ [(sep', ())] ++ AbsIndex r' = AbsIndex l ++ [(sep, ())] ++ AbsIndex r := by
  have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hSep hL hR hOwn hNd hSub
  cases hRes : rebalanceIndexPair cap minFill l sep r st with
  | merged m st' => rw [hRes] at hReb; exact hReb.2.1
  | pair l' sep' r' st' => rw [hRes] at hReb; exact hReb.2.2.2.1

/-- Theorem 4a (`root_shrink_correct`, Table):
    When an interior Table root collapses (`shrunk = true`), height drops by exactly 1,
    `AbsTable` is preserved, and the root page ID is preserved. -/
theorem table_root_shrink_correct {h : Nat} {t : TableTree} {st : OwnershipState}
    (hTree : TableTreeInv none none h t)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : t.pages.Nodup)
    (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
    let (t', _, shrunk) := shrinkTableRoot t st
    (shrunk = true → t'.height + 1 = t.height) ∧
    AbsTable t' = AbsTable t ∧
    t'.rootPage = t.rootPage := by
  have hSh := shrinkTableRoot_spec hTree hOwn hNd hSub
  exact ⟨hSh.2.2.2.1, hSh.2.1, hSh.2.2.1⟩

/-- Theorem 4b (`root_shrink_correct`, Index):
    When an interior Index root collapses (`shrunk = true`), height drops by exactly 1,
    `AbsIndex` is preserved, and the root page ID is preserved. -/
theorem index_root_shrink_correct {h : Nat} {t : IndexTree} {st : OwnershipState}
    (hTree : IndexTreeInv none none h t)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : t.pages.Nodup)
    (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
    let (t', _, shrunk) := shrinkIndexRoot t st
    (shrunk = true → t'.height + 1 = t.height) ∧
    AbsIndex t' = AbsIndex t ∧
    t'.rootPage = t.rootPage := by
  have hSh := shrinkIndexRoot_spec hTree hOwn hNd hSub
  exact ⟨hSh.2.2.2.1, hSh.2.1, hSh.2.2.1⟩

/-- Theorem 5 (`reclaim_no_leak_or_double_free`):
    Reclaiming any duplicate-free list of reserved pages `ps` via `freePagesOwn` never
    double-frees (`Disjoint ps st.free`), never leaks (`reserved'.length + free'.length = pageCount`
    and `free'.length = st.free.length + ps.length`), and preserves `OwnershipInv`. -/
theorem reclaim_no_leak_or_double_free (st : OwnershipState) (ps : List Nat)
    (hInv : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : ps.Nodup) (hSub : ∀ p, p ∈ ps → p ∈ st.reserved) :
    let st' := freePagesOwn st ps
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    Disjoint ps st.free ∧
    st'.reserved.length + st'.free.length = st.pageCount ∧
    st'.free.length = st.free.length + ps.length := by
  have hFP := freePagesOwn_spec st ps hInv hNd hSub
  exact ⟨hFP.1, hFP.2.2.2.2.1, hFP.2.2.1, hFP.2.2.2.1⟩

/-- Theorem 6a (`delete_corrupt_or_error_atomic`, Table):
    On corruption/error (`ok = false` or `cap < 2`), `deleteTableAtomic` returns `.error ()`
    and leaves the entire `TableInsertState` untouched; on success, it preserves all
    invariants and refines `OrderedMap.erase`. -/
theorem table_delete_corrupt_or_error_atomic (cap minFill : Nat) (ok : Bool)
    (s : TableInsertState) (hInv : TableDeleteStateInv s) (k : RowId) :
    match deleteTableAtomic cap minFill ok s k with
    | (.error (), s') => s' = s
    | (.ok (s', _), s'') =>
        s'' = s' ∧
        TableDeleteStateInv s' ∧
        AbsTable s'.tree = OrderedMap.erase compareRowid k (AbsTable s.tree) ∧
        s'.own.reserved.length + s'.own.free.length = s.own.pageCount := by
  unfold deleteTableAtomic
  by_cases hFail : !ok ∨ cap < 2
  · simp only [hFail, ↓reduceIte]
  · simp only [hFail, ↓reduceIte]
    have hCap : 2 ≤ cap := by omega
    have hCore := table_delete_core (minFill := minFill) hCap s hInv k
    exact ⟨trivial, hCore.2.1, hCore.1, hCore.2.2.2.2.1⟩

/-- Theorem 6b (`delete_corrupt_or_error_atomic`, Index):
    On corruption/error (`ok = false` or `cap < 2`), `deleteIndexAtomic` returns `.error ()`
    and leaves the entire `IndexInsertState` untouched; on success, it preserves all
    invariants and refines `OrderedMap.erase`. -/
theorem index_delete_corrupt_or_error_atomic (cap minFill : Nat) (ok : Bool)
    (s : IndexInsertState) (hInv : IndexDeleteStateInv s)
    (hNe : s.tree.height > 0 → IndexNonEmptyLeaves s.tree) (k : IndexKey) :
    match deleteIndexAtomic cap minFill ok s k with
    | (.error (), s') => s' = s
    | (.ok (s', _), s'') =>
        s'' = s' ∧
        IndexDeleteStateInv s' ∧
        AbsIndex s'.tree = OrderedMap.erase compareRecordBinary k (AbsIndex s.tree) ∧
        s'.own.reserved.length + s'.own.free.length = s.own.pageCount := by
  unfold deleteIndexAtomic
  by_cases hFail : !ok ∨ cap < 2
  · simp only [hFail, ↓reduceIte]
  · simp only [hFail, ↓reduceIte]
    have hCap : 2 ≤ cap := by omega
    have hCore := index_delete_core (minFill := minFill) hCap s hInv hNe k
    exact ⟨trivial, hCore.2.1, hCore.1, hCore.2.2.2.2.1⟩

end VSqlite.Proofs.BTree
