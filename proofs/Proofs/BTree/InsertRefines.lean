/-
  Kernel-checked Lean 4 top-level theorems for Phase 2.5 (Table & Index B-Tree
  Insertion, Cascading Splits, Root Growth & Error Atomicity — Module 5 of 5):
  1. `insert_refines_ordered_map` (`table_insert_refines_ordered_map`, `index_insert_refines_ordered_map`)
  2. `insert_preserves_structure` (`TreeInv`, `OwnershipInv`, `SortedKeys`, `BalancedLeaves`,
     `AcyclicTree`, `DisjointOverflow`, plus root-page-ID preservation)
  3. `root_split_height` & `non_root_split_height`
  4. `insert_corrupt_or_error_atomic`

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Insert
import Proofs.BTree.InsertTable
import Proofs.BTree.InsertIndex

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Top-Level Table B+Tree Insertion Theorems -/

private theorem table_insert_core {cap : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableStateInv s) (k : RowId) (v : Payload) :
    let (t', own', rootSplit) := insertTable cap s.tree s.own k v
    let h' := if rootSplit then s.height + 1 else s.height
    let s' : TableInsertState := { tree := t', height := h', own := own', overflow := s.overflow }
    AbsTable t' = OrderedMap.insert compareRowid k v (AbsTable s.tree) ∧
    TableStateInv s' ∧
    t'.rootPage = s.tree.rootPage ∧
    t'.height = (if rootSplit then s.tree.height + 1 else s.tree.height) := by
  rcases hInv with ⟨hTree, hOwn, hSub, _hSort, _hBal, hAcyc, hOv⟩
  have hHeight0 : s.tree.height = s.height := tableTreeInv_height hTree
  have hGo := insertTableGo_spec hCap s.tree (k := k) (v := v) hTree (by simp [tableKeyInBounds]) hOwn hAcyc hSub
  unfold insertTable
  generalize hCall : insertTableGo cap s.tree s.own k v = res at hGo ⊢
  cases res with
  | same t' st' =>
      rcases hGo with ⟨hTree', hAbs', hOwn', hNd', hSub', hMono, hNew, hRootEq⟩
      rcases hOv with ⟨hOvNd, hOvDisj, hOvSub⟩
      have hDisj' : Disjoint t'.pages (allOverflowPages s.overflow) := by
        intro p hpT hpOv
        rcases hNew p hpT with hpOld | hpNotOld
        · exact hOvDisj p hpOld hpOv
        · exact hpNotOld (hOvSub p hpOv)
      have hOv' : DisjointOverflow t'.pages st'.reserved s.overflow :=
        ⟨hOvNd, hDisj', fun p hp => hMono p (hOvSub p hp)⟩
      refine ⟨hAbs', ⟨hTree', hOwn', hSub', tableTreeInv_sorted hTree',
        tableTreeInv_balanced hTree', hNd', hOv'⟩, hRootEq, ?_⟩
      simp [tableTreeInv_height hTree', hHeight0]
  | split l sep r st' =>
      rcases hGo with ⟨hSep, _, hL, hR, hAbs', hOwn', hNd', hSub', hMono, hNew, hLRoot⟩
      have hAl := allocPageOwn_preserves_inv st' hOwn'
      rcases hAl with ⟨hOwn'', hpLNot', hpLIn'', hMono'⟩
      have hLPages : l.pages = s.tree.rootPage :: l.pages.tail := by
        cases l <;> simp [TableTree.rootPage, TableTree.pages] at hLRoot ⊢ <;> exact hLRoot
      have hTree' : TableTreeInv none none (s.height + 1)
          (.interior s.tree.rootPage [(reRootTable l (allocPageOwn st').2, sep)] r) := by
        simp only [TableTreeInv, TableCellsInv]
        exact ⟨hSep, reRootTable_inv hL, hR⟩
      have hAbsNew : AbsTable (.interior s.tree.rootPage [(reRootTable l (allocPageOwn st').2, sep)] r) =
          OrderedMap.insert compareRowid k v (AbsTable s.tree) := by
        simp only [AbsTable, AbsTableCells, List.append_nil, reRootTable_abs]
        exact hAbs'
      have hNdParts : l.pages.Nodup ∧ r.pages.Nodup ∧ ∀ a ∈ l.pages, ∀ b ∈ r.pages, a ≠ b :=
        List.nodup_append.mp hNd'
      have hLTailNd : l.pages.tail.Nodup := by
        rw [hLPages, List.nodup_cons] at hNdParts; exact hNdParts.1.2
      have hRootNotLTail : s.tree.rootPage ∉ l.pages.tail := by
        rw [hLPages, List.nodup_cons] at hNdParts; exact hNdParts.1.1
      have hRootNotR : s.tree.rootPage ∉ r.pages := by
        intro hIn
        exact hNdParts.2.2 s.tree.rootPage (hLPages ▸ List.mem_cons_self ..) s.tree.rootPage hIn rfl
      have hRootInSt' : s.tree.rootPage ∈ st'.reserved :=
        hSub' s.tree.rootPage (List.mem_append_left _ (hLPages ▸ List.mem_cons_self ..))
      have hpLNeRoot : (allocPageOwn st').2 ≠ s.tree.rootPage :=
        fun hEq => hpLNot' (hEq ▸ hRootInSt')
      have hpLNotTail : (allocPageOwn st').2 ∉ l.pages.tail := by
        intro hIn
        exact hpLNot' (hSub' _ (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hIn)))
      have hpLNotR : (allocPageOwn st').2 ∉ r.pages := by
        intro hIn
        exact hpLNot' (hSub' _ (List.mem_append_right _ hIn))
      have hNewPagesNd : (TableTree.interior s.tree.rootPage
          [(reRootTable l (allocPageOwn st').2, sep)] r).pages.Nodup := by
        simp only [TableTree.pages, TableTree.cellsPages, reRootTable_pages, List.append_nil,
          List.cons_append, List.nodup_cons]
        refine ⟨?_, ?_, ?_⟩
        · intro hIn
          rcases List.mem_cons.mp hIn with hEq | hIn2
          · exact hpLNeRoot hEq.symm
          · rcases List.mem_append.mp hIn2 with h1 | h2
            · exact hRootNotLTail h1
            · exact hRootNotR h2
        · intro hIn
          rcases List.mem_append.mp hIn with h1 | h2
          · exact hpLNotTail h1
          · exact hpLNotR h2
        · apply nodup_append_new hLTailNd hNdParts.2.1
          intro q hqL hqR
          exact hNdParts.2.2 q (hLPages ▸ List.mem_cons_of_mem _ hqL) q hqR rfl
      have hSubNew : ∀ p, p ∈ (TableTree.interior s.tree.rootPage
          [(reRootTable l (allocPageOwn st').2, sep)] r).pages → p ∈ (allocPageOwn st').1.reserved := by
        intro p hp
        simp only [TableTree.pages, TableTree.cellsPages, reRootTable_pages, List.append_nil,
          List.cons_append, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | rfl | hp1 | hp2
        · exact hMono' _ hRootInSt'
        · exact hpLIn''
        · exact hMono' p (hSub' p (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hp1)))
        · exact hMono' p (hSub' p (List.mem_append_right _ hp2))
      rcases hOv with ⟨hOvNd, hOvDisj, hOvSub⟩
      have hOv' : DisjointOverflow (TableTree.interior s.tree.rootPage
          [(reRootTable l (allocPageOwn st').2, sep)] r).pages
          (allocPageOwn st').1.reserved s.overflow := by
        refine ⟨hOvNd, ?_, fun p hp => hMono' p (hMono p (hOvSub p hp))⟩
        intro p hpT hpOv
        simp only [TableTree.pages, TableTree.cellsPages, reRootTable_pages, List.append_nil,
          List.cons_append, List.mem_cons, List.mem_append] at hpT
        rcases hpT with rfl | rfl | hp1 | hp2
        · have hRootOld : s.tree.rootPage ∈ s.tree.pages := by
            cases s.tree <;> simp [TableTree.rootPage, TableTree.pages]
          exact hOvDisj _ hRootOld hpOv
        · exact hpLNot' (hMono _ (hOvSub _ hpOv))
        · rcases hNew p (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hp1)) with hOld | hFresh
          · exact hOvDisj p hOld hpOv
          · exact hFresh (hOvSub p hpOv)
        · rcases hNew p (List.mem_append_right _ hp2) with hOld | hFresh
          · exact hOvDisj p hOld hpOv
          · exact hFresh (hOvSub p hpOv)
      refine ⟨hAbsNew, ⟨hTree', hOwn'', hSubNew, tableTreeInv_sorted hTree',
        tableTreeInv_balanced hTree', hNewPagesNd, hOv'⟩, rfl, ?_⟩
      simp only [TableTree.height, tableTreeInv_height hR, hHeight0, ↓reduceIte]

/-- Theorem 1 (Table): `AbsTable tree' = OrderedMap.insert compareRowid k v (AbsTable tree)`. -/
theorem table_insert_refines_ordered_map {cap : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableStateInv s) (k : RowId) (v : Payload) :
    AbsTable (insertTable cap s.tree s.own k v).1 =
      OrderedMap.insert compareRowid k v (AbsTable s.tree) :=
  (table_insert_core hCap s hInv k v).1

/-- Theorem 2 (Table): Insertion preserves all 6 structural invariants (`TreeInv`, `OwnershipInv`,
    `SortedKeys`, `BalancedLeaves`, `AcyclicTree`, `DisjointOverflow`) and root page ID. -/
theorem table_insert_preserves_structure {cap : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableStateInv s) (k : RowId) (v : Payload) :
    let (t', own', rootSplit) := insertTable cap s.tree s.own k v
    let h' := if rootSplit then s.height + 1 else s.height
    TableStateInv { tree := t', height := h', own := own', overflow := s.overflow } ∧
    t'.rootPage = s.tree.rootPage :=
  ⟨(table_insert_core hCap s hInv k v).2.1, (table_insert_core hCap s hInv k v).2.2.1⟩

/-- Theorem 3a (Table): Root split increases tree height by exactly 1. -/
theorem table_root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableStateInv s) (k : RowId) (v : Payload)
    (hSplit : (insertTable cap s.tree s.own k v).2.2 = true) :
    (insertTable cap s.tree s.own k v).1.height = s.tree.height + 1 := by
  have h : (insertTable cap s.tree s.own k v).1.height =
      (if (insertTable cap s.tree s.own k v).2.2 then s.tree.height + 1 else s.tree.height) :=
    (table_insert_core hCap s hInv k v).2.2.2
  rw [hSplit] at h
  exact h

/-- Theorem 3b (Table): Non-root split preserves tree height exactly. -/
theorem table_non_root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (s : TableInsertState) (hInv : TableStateInv s) (k : RowId) (v : Payload)
    (hNoSplit : (insertTable cap s.tree s.own k v).2.2 = false) :
    (insertTable cap s.tree s.own k v).1.height = s.tree.height := by
  have h : (insertTable cap s.tree s.own k v).1.height =
      (if (insertTable cap s.tree s.own k v).2.2 then s.tree.height + 1 else s.tree.height) :=
    (table_insert_core hCap s hInv k v).2.2.2
  rw [hNoSplit] at h
  exact h

/-- Theorem 4 (Table): Corrupt input or error leaves pre-state completely unchanged (atomic rollback). -/
theorem table_insert_corrupt_or_error_atomic (cap : Nat) (ok : Bool)
    (s : TableInsertState) (k : RowId) (v : Payload)
    (hErr : (insertTableAtomic cap ok s k v).1 = .error ()) :
    (insertTableAtomic cap ok s k v).2 = s := by
  unfold insertTableAtomic at hErr ⊢
  split at hErr
  · simp_all
  · simp at hErr

/-! ### 2. Top-Level Index B-Tree Insertion Theorems -/

private theorem index_insert_core {cap : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexStateInv s) (k : IndexKey) :
    let (t', own', rootSplit) := insertIndex cap s.tree s.own k
    let h' := if rootSplit then s.height + 1 else s.height
    let s' : IndexInsertState := { tree := t', height := h', own := own', overflow := s.overflow }
    AbsIndex t' = OrderedMap.insert compareRecordBinary k () (AbsIndex s.tree) ∧
    IndexStateInv s' ∧
    t'.rootPage = s.tree.rootPage ∧
    t'.height = (if rootSplit then s.tree.height + 1 else s.tree.height) := by
  rcases hInv with ⟨hTree, hOwn, hSub, _hSort, _hBal, hAcyc, hOv⟩
  have hHeight0 : s.tree.height = s.height := indexTreeInv_height hTree
  have hGo := insertIndexGo_spec hCap s.tree (k := k) hTree (by simp [indexKeyInBounds]) hOwn hAcyc hSub
  unfold insertIndex
  generalize hCall : insertIndexGo cap s.tree s.own k = res at hGo ⊢
  cases res with
  | same t' st' =>
      rcases hGo with ⟨hTree', hAbs', hOwn', hNd', hSub', hMono, hNew, hRootEq⟩
      rcases hOv with ⟨hOvNd, hOvDisj, hOvSub⟩
      have hDisj' : Disjoint t'.pages (allOverflowPages s.overflow) := by
        intro p hpT hpOv
        rcases hNew p hpT with hpOld | hpNotOld
        · exact hOvDisj p hpOld hpOv
        · exact hpNotOld (hOvSub p hpOv)
      have hOv' : DisjointOverflow t'.pages st'.reserved s.overflow :=
        ⟨hOvNd, hDisj', fun p hp => hMono p (hOvSub p hp)⟩
      refine ⟨hAbs', ⟨hTree', hOwn', hSub', indexTreeInv_sorted hTree',
        indexTreeInv_balanced hTree', hNd', hOv'⟩, hRootEq, ?_⟩
      simp [indexTreeInv_height hTree', hHeight0]
  | split l sep r st' =>
      rcases hGo with ⟨hSep, hL, hR, hAbs', hOwn', hNd', hSub', hMono, hNew, hLRoot⟩
      have hAl := allocPageOwn_preserves_inv st' hOwn'
      rcases hAl with ⟨hOwn'', hpLNot', hpLIn'', hMono'⟩
      have hLPages : l.pages = s.tree.rootPage :: l.pages.tail := by
        cases l <;> simp [IndexTree.rootPage, IndexTree.pages] at hLRoot ⊢ <;> exact hLRoot
      have hTree' : IndexTreeInv none none (s.height + 1)
          (.interior s.tree.rootPage [(reRootIndex l (allocPageOwn st').2, sep)] r) := by
        simp only [IndexTreeInv, IndexCellsInv]
        exact ⟨hSep, reRootIndex_inv hL, hR⟩
      have hAbsNew : AbsIndex (.interior s.tree.rootPage [(reRootIndex l (allocPageOwn st').2, sep)] r) =
          OrderedMap.insert compareRecordBinary k () (AbsIndex s.tree) := by
        simp only [AbsIndex, AbsIndexCells, List.append_nil, reRootIndex_abs]
        exact hAbs'
      have hNdParts : l.pages.Nodup ∧ r.pages.Nodup ∧ ∀ a ∈ l.pages, ∀ b ∈ r.pages, a ≠ b :=
        List.nodup_append.mp hNd'
      have hLTailNd : l.pages.tail.Nodup := by
        rw [hLPages, List.nodup_cons] at hNdParts; exact hNdParts.1.2
      have hRootNotLTail : s.tree.rootPage ∉ l.pages.tail := by
        rw [hLPages, List.nodup_cons] at hNdParts; exact hNdParts.1.1
      have hRootNotR : s.tree.rootPage ∉ r.pages := by
        intro hIn
        exact hNdParts.2.2 s.tree.rootPage (hLPages ▸ List.mem_cons_self ..) s.tree.rootPage hIn rfl
      have hRootInSt' : s.tree.rootPage ∈ st'.reserved :=
        hSub' s.tree.rootPage (List.mem_append_left _ (hLPages ▸ List.mem_cons_self ..))
      have hpLNeRoot : (allocPageOwn st').2 ≠ s.tree.rootPage :=
        fun hEq => hpLNot' (hEq ▸ hRootInSt')
      have hpLNotTail : (allocPageOwn st').2 ∉ l.pages.tail := by
        intro hIn
        exact hpLNot' (hSub' _ (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hIn)))
      have hpLNotR : (allocPageOwn st').2 ∉ r.pages := by
        intro hIn
        exact hpLNot' (hSub' _ (List.mem_append_right _ hIn))
      have hNewPagesNd : (IndexTree.interior s.tree.rootPage
          [(reRootIndex l (allocPageOwn st').2, sep)] r).pages.Nodup := by
        simp only [IndexTree.pages, IndexTree.cellsPages, reRootIndex_pages, List.append_nil,
          List.cons_append, List.nodup_cons]
        refine ⟨?_, ?_, ?_⟩
        · intro hIn
          rcases List.mem_cons.mp hIn with hEq | hIn2
          · exact hpLNeRoot hEq.symm
          · rcases List.mem_append.mp hIn2 with h1 | h2
            · exact hRootNotLTail h1
            · exact hRootNotR h2
        · intro hIn
          rcases List.mem_append.mp hIn with h1 | h2
          · exact hpLNotTail h1
          · exact hpLNotR h2
        · apply nodup_append_new hLTailNd hNdParts.2.1
          intro q hqL hqR
          exact hNdParts.2.2 q (hLPages ▸ List.mem_cons_of_mem _ hqL) q hqR rfl
      have hSubNew : ∀ p, p ∈ (IndexTree.interior s.tree.rootPage
          [(reRootIndex l (allocPageOwn st').2, sep)] r).pages → p ∈ (allocPageOwn st').1.reserved := by
        intro p hp
        simp only [IndexTree.pages, IndexTree.cellsPages, reRootIndex_pages, List.append_nil,
          List.cons_append, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | rfl | hp1 | hp2
        · exact hMono' _ hRootInSt'
        · exact hpLIn''
        · exact hMono' p (hSub' p (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hp1)))
        · exact hMono' p (hSub' p (List.mem_append_right _ hp2))
      rcases hOv with ⟨hOvNd, hOvDisj, hOvSub⟩
      have hOv' : DisjointOverflow (IndexTree.interior s.tree.rootPage
          [(reRootIndex l (allocPageOwn st').2, sep)] r).pages
          (allocPageOwn st').1.reserved s.overflow := by
        refine ⟨hOvNd, ?_, fun p hp => hMono' p (hMono p (hOvSub p hp))⟩
        intro p hpT hpOv
        simp only [IndexTree.pages, IndexTree.cellsPages, reRootIndex_pages, List.append_nil,
          List.cons_append, List.mem_cons, List.mem_append] at hpT
        rcases hpT with rfl | rfl | hp1 | hp2
        · have hRootOld : s.tree.rootPage ∈ s.tree.pages := by
            cases s.tree <;> simp [IndexTree.rootPage, IndexTree.pages]
          exact hOvDisj _ hRootOld hpOv
        · exact hpLNot' (hMono _ (hOvSub _ hpOv))
        · rcases hNew p (List.mem_append_left _ (hLPages ▸ List.mem_cons_of_mem _ hp1)) with hOld | hFresh
          · exact hOvDisj p hOld hpOv
          · exact hFresh (hOvSub p hpOv)
        · rcases hNew p (List.mem_append_right _ hp2) with hOld | hFresh
          · exact hOvDisj p hOld hpOv
          · exact hFresh (hOvSub p hpOv)
      refine ⟨hAbsNew, ⟨hTree', hOwn'', hSubNew, indexTreeInv_sorted hTree',
        indexTreeInv_balanced hTree', hNewPagesNd, hOv'⟩, rfl, ?_⟩
      simp only [IndexTree.height, indexTreeInv_height hR, hHeight0, ↓reduceIte]

/-- Theorem 1 (Index): `AbsIndex tree' = OrderedMap.insert compareRecordBinary k () (AbsIndex tree)`. -/
theorem index_insert_refines_ordered_map {cap : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexStateInv s) (k : IndexKey) :
    AbsIndex (insertIndex cap s.tree s.own k).1 =
      OrderedMap.insert compareRecordBinary k () (AbsIndex s.tree) :=
  (index_insert_core hCap s hInv k).1

/-- Theorem 2 (Index): Insertion preserves all 6 structural invariants and root page ID. -/
theorem index_insert_preserves_structure {cap : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexStateInv s) (k : IndexKey) :
    let (t', own', rootSplit) := insertIndex cap s.tree s.own k
    let h' := if rootSplit then s.height + 1 else s.height
    IndexStateInv { tree := t', height := h', own := own', overflow := s.overflow } ∧
    t'.rootPage = s.tree.rootPage :=
  ⟨(index_insert_core hCap s hInv k).2.1, (index_insert_core hCap s hInv k).2.2.1⟩

/-- Theorem 3a (Index): Root split increases tree height by exactly 1. -/
theorem index_root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexStateInv s) (k : IndexKey)
    (hSplit : (insertIndex cap s.tree s.own k).2.2 = true) :
    (insertIndex cap s.tree s.own k).1.height = s.tree.height + 1 := by
  have h : (insertIndex cap s.tree s.own k).1.height =
      (if (insertIndex cap s.tree s.own k).2.2 then s.tree.height + 1 else s.tree.height) :=
    (index_insert_core hCap s hInv k).2.2.2
  rw [hSplit] at h
  exact h

/-- Theorem 3b (Index): Non-root split preserves tree height exactly. -/
theorem index_non_root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (s : IndexInsertState) (hInv : IndexStateInv s) (k : IndexKey)
    (hNoSplit : (insertIndex cap s.tree s.own k).2.2 = false) :
    (insertIndex cap s.tree s.own k).1.height = s.tree.height := by
  have h : (insertIndex cap s.tree s.own k).1.height =
      (if (insertIndex cap s.tree s.own k).2.2 then s.tree.height + 1 else s.tree.height) :=
    (index_insert_core hCap s hInv k).2.2.2
  rw [hNoSplit] at h
  exact h

/-- Theorem 4 (Index): Corrupt input or error leaves pre-state completely unchanged (atomic rollback). -/
theorem index_insert_corrupt_or_error_atomic (cap : Nat) (ok : Bool)
    (s : IndexInsertState) (k : IndexKey)
    (hErr : (insertIndexAtomic cap ok s k).1 = .error ()) :
    (insertIndexAtomic cap ok s k).2 = s := by
  unfold insertIndexAtomic at hErr ⊢
  split at hErr
  · simp_all
  · simp at hErr

/-! ### 3. Unified Table + Index Aliases Matching `#DBResearch/17` Theorem Names -/

theorem insert_refines_ordered_map {cap : Nat} (hCap : 2 ≤ cap)
    (sT : TableInsertState) (hT : TableStateInv sT) (rk : RowId) (rv : Payload)
    (sI : IndexInsertState) (hI : IndexStateInv sI) (ik : IndexKey) :
    AbsTable (insertTable cap sT.tree sT.own rk rv).1 =
      OrderedMap.insert compareRowid rk rv (AbsTable sT.tree) ∧
    AbsIndex (insertIndex cap sI.tree sI.own ik).1 =
      OrderedMap.insert compareRecordBinary ik () (AbsIndex sI.tree) :=
  ⟨table_insert_refines_ordered_map hCap sT hT rk rv,
   index_insert_refines_ordered_map hCap sI hI ik⟩

theorem insert_preserves_structure {cap : Nat} (hCap : 2 ≤ cap)
    (sT : TableInsertState) (hT : TableStateInv sT) (rk : RowId) (rv : Payload)
    (sI : IndexInsertState) (hI : IndexStateInv sI) (ik : IndexKey) :
    (let (t', own', rs) := insertTable cap sT.tree sT.own rk rv
     TableStateInv { tree := t', height := if rs then sT.height + 1 else sT.height,
                     own := own', overflow := sT.overflow } ∧ t'.rootPage = sT.tree.rootPage) ∧
    (let (t', own', rs) := insertIndex cap sI.tree sI.own ik
     IndexStateInv { tree := t', height := if rs then sI.height + 1 else sI.height,
                     own := own', overflow := sI.overflow } ∧ t'.rootPage = sI.tree.rootPage) :=
  ⟨table_insert_preserves_structure hCap sT hT rk rv,
   index_insert_preserves_structure hCap sI hI ik⟩

theorem root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (sT : TableInsertState) (hT : TableStateInv sT) (rk : RowId) (rv : Payload)
    (hSplitT : (insertTable cap sT.tree sT.own rk rv).2.2 = true)
    (sI : IndexInsertState) (hI : IndexStateInv sI) (ik : IndexKey)
    (hSplitI : (insertIndex cap sI.tree sI.own ik).2.2 = true) :
    (insertTable cap sT.tree sT.own rk rv).1.height = sT.tree.height + 1 ∧
    (insertIndex cap sI.tree sI.own ik).1.height = sI.tree.height + 1 :=
  ⟨table_root_split_height hCap sT hT rk rv hSplitT,
   index_root_split_height hCap sI hI ik hSplitI⟩

theorem non_root_split_height {cap : Nat} (hCap : 2 ≤ cap)
    (sT : TableInsertState) (hT : TableStateInv sT) (rk : RowId) (rv : Payload)
    (hNoSplitT : (insertTable cap sT.tree sT.own rk rv).2.2 = false)
    (sI : IndexInsertState) (hI : IndexStateInv sI) (ik : IndexKey)
    (hNoSplitI : (insertIndex cap sI.tree sI.own ik).2.2 = false) :
    (insertTable cap sT.tree sT.own rk rv).1.height = sT.tree.height ∧
    (insertIndex cap sI.tree sI.own ik).1.height = sI.tree.height :=
  ⟨table_non_root_split_height hCap sT hT rk rv hNoSplitT,
   index_non_root_split_height hCap sI hI ik hNoSplitI⟩

theorem insert_corrupt_or_error_atomic (cap : Nat) (ok : Bool)
    (sT : TableInsertState) (rk : RowId) (rv : Payload)
    (hErrT : (insertTableAtomic cap ok sT rk rv).1 = .error ())
    (sI : IndexInsertState) (ik : IndexKey)
    (hErrI : (insertIndexAtomic cap ok sI ik).1 = .error ()) :
    (insertTableAtomic cap ok sT rk rv).2 = sT ∧
    (insertIndexAtomic cap ok sI ik).2 = sI :=
  ⟨table_insert_corrupt_or_error_atomic cap ok sT rk rv hErrT,
   index_insert_corrupt_or_error_atomic cap ok sI ik hErrI⟩

end VSqlite.Proofs.BTree
