/-
  Kernel-checked Lean 4 proofs for recursive Table B+Tree (`0x05`/`0x0D`) deletion
  and bottom-up rebalancing (`deleteTableGo_spec`, `deleteTableCells_spec`)
  (Phase 2.6 — Module 3 of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteRebalanceTable

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-- Post-condition for `deleteTableGo`. -/
def TableDelGoPost (lo hi : Option RowId) (h : Nat) (t : TableTree) (st : OwnershipState)
    (k : RowId) (res : TableTree × OwnershipState) : Prop :=
  let (t', st') := res
  TableTreeInv lo hi h t' ∧
  AbsTable t' = OrderedMap.erase compareRowid k (AbsTable t) ∧
  OwnershipInv st'.pageCount st'.reserved st'.free ∧
  t'.pages.Nodup ∧
  (∀ p, p ∈ t'.pages → p ∈ st'.reserved) ∧
  (∀ p, p ∈ t'.pages → p ∈ t.pages) ∧
  (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
  (∀ p, p ∉ t.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved)) ∧
  t'.rootPage = t.rootPage

/-- Post-condition for `deleteTableCells`. -/
def TableDelCellsPost (lo hi : Option RowId) (h : Nat) (cells : List (TableTree × RowId))
    (r : TableTree) (st : OwnershipState) (k : RowId)
    (res : List (TableTree × RowId) × TableTree × OwnershipState) : Prop :=
  let (cells', r', st') := res
  TableCellsInv lo hi h cells' r' ∧
  AbsTableCells cells' ++ AbsTable r' =
    OrderedMap.erase compareRowid k (AbsTableCells cells ++ AbsTable r) ∧
  OwnershipInv st'.pageCount st'.reserved st'.free ∧
  (TableTree.cellsPages cells' ++ r'.pages).Nodup ∧
  (∀ p, p ∈ TableTree.cellsPages cells' ++ r'.pages → p ∈ st'.reserved) ∧
  (∀ p, p ∈ TableTree.cellsPages cells' ++ r'.pages → p ∈ TableTree.cellsPages cells ++ r.pages) ∧
  (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
  (∀ p, p ∉ TableTree.cellsPages cells ++ r.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved))

private theorem table_all_gt_of_inv_gt {h : Nat} {ck : RowId} {hi : Option RowId}
    {t : TableTree} {k : RowId}
    (hInv : TableTreeInv (some ck) hi h t) (hKLe : compareRowid k ck != .gt) :
    ∀ e ∈ AbsTable t, compareRowid e.1 k = .gt := by
  intro e he
  have hB := tableTreeInv_all_inBounds hInv e he
  simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hB
  have hCkLtE : compareRowid ck e.1 = .lt := cmp_lt_of_gt compareRowid_lawful hB.1
  have hKLtE : compareRowid k e.1 = .lt := by
    cases hCmp : compareRowid k ck with
    | lt => exact compareRowid_lawful.trans_lt k ck e.1 hCmp hCkLtE
    | eq =>
        have hEq : k = ck := by
          unfold compareRowid at hCmp
          simp only [compare, compareOfLessAndEq] at hCmp
          split at hCmp
          · contradiction
          · split at hCmp <;> first | assumption | contradiction
        rwa [hEq]
    | gt => simp [hCmp] at hKLe
  exact cmp_gt_of_lt compareRowid_lawful hKLtE

private theorem table_all_lt_of_inv_lt {h : Nat} {lo : Option RowId} {ck : RowId}
    {t : TableTree} {k : RowId}
    (hInv : TableTreeInv lo (some ck) h t) (hKGt : compareRowid k ck = .gt) :
    ∀ e ∈ AbsTable t, compareRowid e.1 k = .lt := by
  intro e he
  have hB := tableTreeInv_all_inBounds hInv e he
  simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hB
  have hCkLtK : compareRowid ck k = .lt := cmp_lt_of_gt compareRowid_lawful hKGt
  cases hCmp : compareRowid e.1 ck with
  | lt => exact compareRowid_lawful.trans_lt e.1 ck k hCmp hCkLtK
  | eq =>
      have hEq : e.1 = ck := by
        unfold compareRowid at hCmp
        simp only [compare, compareOfLessAndEq] at hCmp
        split at hCmp
        · contradiction
        · split at hCmp <;> first | assumption | contradiction
      rwa [hEq]
  | gt => exact absurd hCmp hB.2

private theorem table_cells_all_gt_of_inv_gt {h : Nat} {ck : RowId} {hi : Option RowId}
    {cs : List (TableTree × RowId)} {r : TableTree} {k : RowId}
    (hInv : TableCellsInv (some ck) hi h cs r) (hKLe : compareRowid k ck != .gt) :
    ∀ e ∈ AbsTableCells cs ++ AbsTable r, compareRowid e.1 k = .gt := by
  have hTree : TableTreeInv (some ck) hi (h + 1) (.interior 0 cs r) := by
    simp only [TableTreeInv]; exact hInv
  exact table_all_gt_of_inv_gt hTree hKLe

mutual
  theorem deleteTableGo_spec {cap minFill : Nat} (hCap : 2 ≤ cap)
      (t : TableTree) {lo hi : Option RowId} {h : Nat} {st : OwnershipState} {k : RowId}
      (hTree : TableTreeInv lo hi h t)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : t.pages.Nodup)
      (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
      TableDelGoPost lo hi h t st k (deleteTableGo cap minFill t st k) := by
    match t with
    | .leaf p entries =>
        cases h with
        | succ _ => simp [TableTreeInv] at hTree
        | zero =>
            simp only [TableTreeInv] at hTree
            simp only [deleteTableGo, TableDelGoPost, TableTreeInv, AbsTable, TableTree.rootPage]
            exact ⟨tableLeafEntriesValid_erase hTree k, trivial, hOwn, hNd, hSub,
              (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial), trivial⟩
    | .interior p cells r =>
        cases h with
        | zero => simp [TableTreeInv] at hTree
        | succ h' =>
            simp only [TableTreeInv] at hTree
            simp only [TableTree.pages, List.cons_append, List.nodup_cons] at hNd
            rcases hNd with ⟨hpNotChildren, hChildrenNd⟩
            have hChildrenSub : ∀ q, q ∈ TableTree.cellsPages cells ++ r.pages → q ∈ st.reserved :=
              fun q hq => hSub q (by simp only [TableTree.pages, List.cons_append]; exact List.mem_cons_of_mem _ hq)
            have hRec := deleteTableCells_spec (minFill := minFill) hCap cells r hTree hOwn hChildrenNd hChildrenSub (k := k)
            simp only [deleteTableGo]
            generalize hCall : deleteTableCells cap minFill cells r st k = res at hRec ⊢
            rcases res with ⟨cells', r', st'⟩
            rcases hRec with ⟨hCells', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
            have hpNotChildren' : p ∉ TableTree.cellsPages cells' ++ r'.pages :=
              fun hIn => hpNotChildren (hInOld' p hIn)
            have hpRes' : p ∈ st'.reserved :=
              (hOutIff' p hpNotChildren).mpr (hSub p (by simp [TableTree.pages]))
            simp only [TableDelGoPost, TableTreeInv, AbsTable, TableTree.rootPage]
            refine ⟨hCells', hAbs', hOwn', ?_, ?_, ?_, hResSub', ?_, trivial⟩
            · simp only [TableTree.pages, List.cons_append, List.nodup_cons]
              exact ⟨hpNotChildren', hNd'⟩
            · intro q hq
              simp only [TableTree.pages, List.cons_append, List.mem_cons] at hq
              rcases hq with rfl | hqC
              · exact hpRes'
              · exact hSub' q hqC
            · intro q hq
              simp only [TableTree.pages, List.cons_append, List.mem_cons] at hq ⊢
              rcases hq with rfl | hqC
              · exact Or.inl rfl
              · exact Or.inr (hInOld' q hqC)
            · intro q hqNot
              have hqNotC : q ∉ TableTree.cellsPages cells ++ r.pages :=
                fun hIn => hqNot (by simp only [TableTree.pages, List.cons_append]; exact List.mem_cons_of_mem _ hIn)
              exact hOutIff' q hqNotC
  termination_by sizeOf t

  theorem deleteTableCells_spec {cap minFill : Nat} (hCap : 2 ≤ cap)
      (cells : List (TableTree × RowId)) (r : TableTree)
      {lo hi : Option RowId} {h : Nat} {st : OwnershipState} {k : RowId}
      (hCells : TableCellsInv lo hi h cells r)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : (TableTree.cellsPages cells ++ r.pages).Nodup)
      (hSub : ∀ p, p ∈ TableTree.cellsPages cells ++ r.pages → p ∈ st.reserved) :
      TableDelCellsPost lo hi h cells r st k (deleteTableCells cap minFill cells r st k) := by
    match cells with
    | [] =>
        simp only [TableCellsInv] at hCells
        simp only [TableTree.cellsPages, List.nil_append] at hNd hSub
        have hRec := deleteTableGo_spec (minFill := minFill) hCap r hCells hOwn hNd hSub (k := k)
        simp only [deleteTableCells]
        generalize hCall : deleteTableGo cap minFill r st k = res at hRec ⊢
        rcases res with ⟨r', st'⟩
        rcases hRec with ⟨hR', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff', _⟩
        simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
          List.nil_append]
        exact ⟨hR', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
    | [(c, ck)] =>
        simp only [TableCellsInv] at hCells
        rcases hCells with ⟨hck, hc, hr⟩
        simp only [TableTree.cellsPages, List.append_nil] at hNd hSub
        have hNdParts := List.nodup_append.mp hNd
        have hCSub : ∀ p, p ∈ c.pages → p ∈ st.reserved := fun p hp => hSub p (List.mem_append_left _ hp)
        have hRSub : ∀ p, p ∈ r.pages → p ∈ st.reserved := fun p hp => hSub p (List.mem_append_right _ hp)
        simp only [deleteTableCells]
        by_cases hLe : (compareRowid k ck != .gt) = true
        · simp only [hLe, ↓reduceIte]
          have hRec := deleteTableGo_spec (minFill := minFill) hCap c hc hOwn hNdParts.1 hCSub (k := k)
          generalize hCall : deleteTableGo cap minFill c st k = res at hRec ⊢
          rcases res with ⟨c', st'⟩
          rcases hRec with ⟨hc', hAbsC', hOwn', hNdC', hSubC', hInOldC', hResSubC', hOutIffC', _⟩
          have hNdC'R : (c'.pages ++ r.pages).Nodup :=
            nodup_append_new hNdC' hNdParts.2.1 (fun q hqC' hqR =>
              hNdParts.2.2 q (hInOldC' q hqC') q hqR rfl)
          have hSubC'R : ∀ p, p ∈ c'.pages ++ r.pages → p ∈ st'.reserved := by
            intro p hp
            rcases List.mem_append.mp hp with hpC' | hpR
            · exact hSubC' p hpC'
            · have hpNotC : p ∉ c.pages := fun hIn => hNdParts.2.2 p hIn p hpR rfl
              exact (hOutIffC' p hpNotC).mpr (hRSub p hpR)
          have hReb := rebalanceTablePair_spec (minFill := minFill) hCap hck hc' hr hOwn' hNdC'R hSubC'R
          have hAbsErase : AbsTable c' ++ AbsTable r =
              OrderedMap.erase compareRowid k (AbsTable c ++ AbsTable r) := by
            rw [orderedMap_erase_append_right compareRowid_lawful (table_all_gt_of_inv_gt hr hLe), hAbsC']
          generalize hRCall : rebalanceTablePair cap minFill c' ck r st' = reb at hReb ⊢
          cases reb with
          | merged m st'' =>
              rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.nil_append, List.append_nil]
              refine ⟨hM, by rw [hAbsM, hAbsErase], hOwn'', hNdM, hSubM, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_append.mp (hMIn p hp) with h1 | h2
                · exact List.mem_append_left _ (hInOldC' p h1)
                · exact List.mem_append_right _ h2
              · intro p hp; exact hResSubC' p (hResSubM p hp)
              · intro p hpNot
                have hpNotC'R : p ∉ c'.pages ++ r.pages := by
                  intro hIn
                  rcases List.mem_append.mp hIn with h1 | h2
                  · exact hpNot (List.mem_append_left _ (hInOldC' p h1))
                  · exact hpNot (List.mem_append_right _ h2)
                have hpNotC : p ∉ c.pages := fun hIn => hpNot (List.mem_append_left _ hIn)
                rw [hOutIffM p hpNotC'R, hOutIffC' p hpNotC]
          | pair l' sep' r' st'' =>
              rcases hReb with ⟨hSep', _, hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_nil]
              refine ⟨⟨hSep', hL', hR'⟩, by rw [hAbsLR', hAbsErase], hOwn', hNdLR', ?_, ?_, hResSubC', ?_⟩
              · intro p hp; exact hSubC'R p (hLRIn p hp)
              · intro p hp
                rcases List.mem_append.mp (hLRIn p hp) with h1 | h2
                · exact List.mem_append_left _ (hInOldC' p h1)
                · exact List.mem_append_right _ h2
              · intro p hpNot
                exact hOutIffC' p (fun hIn => hpNot (List.mem_append_left _ hIn))
        · simp only [hLe, Bool.false_eq_true, ↓reduceIte]
          have hGt : compareRowid k ck = .gt := by
            cases hCmp : compareRowid k ck with
            | lt => simp [hCmp] at hLe
            | eq => simp [hCmp] at hLe
            | gt => rfl
          have hRec := deleteTableGo_spec (minFill := minFill) hCap r hr hOwn hNdParts.2.1 hRSub (k := k)
          generalize hCall : deleteTableGo cap minFill r st k = res at hRec ⊢
          rcases res with ⟨r', st'⟩
          rcases hRec with ⟨hr', hAbsR', hOwn', hNdR', hSubR', hInOldR', hResSubR', hOutIffR', _⟩
          have hNdCR' : (c.pages ++ r'.pages).Nodup :=
            nodup_append_new hNdParts.1 hNdR' (fun q hqC hqR' =>
              hNdParts.2.2 q hqC q (hInOldR' q hqR') rfl)
          have hSubCR' : ∀ p, p ∈ c.pages ++ r'.pages → p ∈ st'.reserved := by
            intro p hp
            rcases List.mem_append.mp hp with hpC | hpR'
            · have hpNotR : p ∉ r.pages := fun hIn => hNdParts.2.2 p hpC p hIn rfl
              exact (hOutIffR' p hpNotR).mpr (hCSub p hpC)
            · exact hSubR' p hpR'
          have hReb := rebalanceTablePair_spec (minFill := minFill) hCap hck hc hr' hOwn' hNdCR' hSubCR'
          have hAbsErase : AbsTable c ++ AbsTable r' =
              OrderedMap.erase compareRowid k (AbsTable c ++ AbsTable r) := by
            rw [orderedMap_erase_append_left compareRowid_lawful (table_all_lt_of_inv_lt hc hGt), hAbsR']
          generalize hRCall : rebalanceTablePair cap minFill c ck r' st' = reb at hReb ⊢
          cases reb with
          | merged m st'' =>
              rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.nil_append, List.append_nil]
              refine ⟨hM, by rw [hAbsM, hAbsErase], hOwn'', hNdM, hSubM, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_append.mp (hMIn p hp) with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (hInOldR' p h2)
              · intro p hp; exact hResSubR' p (hResSubM p hp)
              · intro p hpNot
                have hpNotCR' : p ∉ c.pages ++ r'.pages := by
                  intro hIn
                  rcases List.mem_append.mp hIn with h1 | h2
                  · exact hpNot (List.mem_append_left _ h1)
                  · exact hpNot (List.mem_append_right _ (hInOldR' p h2))
                have hpNotR : p ∉ r.pages := fun hIn => hpNot (List.mem_append_right _ hIn)
                rw [hOutIffM p hpNotCR', hOutIffR' p hpNotR]
          | pair l' sep' r' st'' =>
              rcases hReb with ⟨hSep', _, hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_nil]
              refine ⟨⟨hSep', hL', hR'⟩, by rw [hAbsLR', hAbsErase], hOwn', hNdLR', ?_, ?_, hResSubR', ?_⟩
              · intro p hp; exact hSubCR' p (hLRIn p hp)
              · intro p hp
                rcases List.mem_append.mp (hLRIn p hp) with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (hInOldR' p h2)
              · intro p hpNot
                exact hOutIffR' p (fun hIn => hpNot (List.mem_append_right _ hIn))
    | (c, ck) :: (c2, ck2) :: rest =>
        simp only [TableCellsInv] at hCells
        rcases hCells with ⟨hck, hc, hck2, hc2, hrest⟩
        simp only [TableTree.cellsPages, List.append_assoc] at hNd hSub
        have hNd1 := List.nodup_append.mp hNd
        have hNd2 := List.nodup_append.mp hNd1.2.1
        have hCSub : ∀ p, p ∈ c.pages → p ∈ st.reserved :=
          fun p hp => hSub p (List.mem_append_left _ hp)
        have hC2Sub : ∀ p, p ∈ c2.pages → p ∈ st.reserved :=
          fun p hp => hSub p (List.mem_append_right _ (List.mem_append_left _ hp))
        have hTailSub : ∀ p, p ∈ TableTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
          fun p hp => hSub p (List.mem_append_right _ (List.mem_append_right _ hp))
        simp only [deleteTableCells]
        by_cases hLe : (compareRowid k ck != .gt) = true
        · simp only [hLe, ↓reduceIte]
          have hRec := deleteTableGo_spec (minFill := minFill) hCap c hc hOwn hNd1.1 hCSub (k := k)
          generalize hCall : deleteTableGo cap minFill c st k = res at hRec ⊢
          rcases res with ⟨c', st'⟩
          rcases hRec with ⟨hc', hAbsC', hOwn', hNdC', hSubC', hInOldC', hResSubC', hOutIffC', _⟩
          have hckInCk2 : tableKeyInBounds lo (some ck2) ck = true := by
            simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hck hck2 ⊢
            refine ⟨hck.1, ?_⟩
            have hlt := cmp_lt_of_gt compareRowid_lawful hck2.1
            rw [hlt]; decide
          have hck2InLoHi : tableKeyInBounds lo hi ck2 = true := by
            apply tableKeyInBounds_mono_lo _ hck2
            cases lo with
            | none => trivial
            | some l =>
                simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                dsimp only; rw [hck.1]; decide
          have hNdC'C2 : (c'.pages ++ c2.pages).Nodup :=
            nodup_append_new hNdC' hNd2.1 (fun q hqC' hqC2 =>
              hNd1.2.2 q (hInOldC' q hqC') q (List.mem_append_left _ hqC2) rfl)
          have hSubC'C2 : ∀ p, p ∈ c'.pages ++ c2.pages → p ∈ st'.reserved := by
            intro p hp
            rcases List.mem_append.mp hp with hpC' | hpC2
            · exact hSubC' p hpC'
            · have hpNotC : p ∉ c.pages :=
                fun hIn => hNd1.2.2 p hIn p (List.mem_append_left _ hpC2) rfl
              exact (hOutIffC' p hpNotC).mpr (hC2Sub p hpC2)
          have hReb := rebalanceTablePair_spec (minFill := minFill) hCap hckInCk2 hc' hc2 hOwn' hNdC'C2 hSubC'C2
          have hTailGt : ∀ e ∈ AbsTableCells ((c2, ck2) :: rest) ++ AbsTable r,
              compareRowid e.1 k = .gt :=
            table_cells_all_gt_of_inv_gt (by simp only [TableCellsInv]; exact ⟨hck2, hc2, hrest⟩) hLe
          have hAbsErase : (AbsTable c' ++ AbsTable c2) ++ (AbsTableCells rest ++ AbsTable r) =
              OrderedMap.erase compareRowid k (AbsTable c ++ (AbsTable c2 ++ AbsTableCells rest ++ AbsTable r)) := by
            have h1 : AbsTable c ++ (AbsTable c2 ++ AbsTableCells rest ++ AbsTable r) =
                AbsTable c ++ (AbsTableCells ((c2, ck2) :: rest) ++ AbsTable r) := by
              simp [AbsTableCells, List.append_assoc]
            rw [h1, orderedMap_erase_append_right compareRowid_lawful hTailGt, hAbsC']
            simp [AbsTableCells, List.append_assoc]
          generalize hRCall : rebalanceTablePair cap minFill c' ck c2 st' = reb at hReb ⊢
          cases reb with
          | merged m st'' =>
              rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_assoc]
              have hTailSub'' : ∀ p, p ∈ TableTree.cellsPages rest ++ r.pages → p ∈ st''.reserved := by
                intro p hp
                have hpNotC : p ∉ c.pages :=
                  fun hIn => hNd1.2.2 p hIn p (List.mem_append_right _ hp) rfl
                have hpNotC'C2 : p ∉ c'.pages ++ c2.pages := by
                  intro hIn
                  rcases List.mem_append.mp hIn with h1 | h2
                  · exact hpNotC (hInOldC' p h1)
                  · exact hNd2.2.2 p h2 p hp rfl
                rw [hOutIffM p hpNotC'C2, hOutIffC' p hpNotC]
                exact hTailSub p hp
              refine ⟨⟨hck2InLoHi, hM, hrest⟩, ?_, hOwn'', ?_, ?_, ?_, ?_, ?_⟩
              · rw [hAbsM, List.append_assoc]; simpa [List.append_assoc] using hAbsErase
              · apply nodup_append_new hNdM hNd2.2.1
                intro q hqM hqT
                rcases List.mem_append.mp (hMIn q hqM) with h1 | h2
                · exact hNd1.2.2 q (hInOldC' q h1) q (List.mem_append_right _ hqT) rfl
                · exact hNd2.2.2 q h2 q hqT rfl
              · intro p hp
                rcases List.mem_append.mp hp with hpM | hpT
                · exact hSubM p hpM
                · exact hTailSub'' p hpT
              · intro p hp
                rcases List.mem_append.mp hp with hpM | hpT
                · rcases List.mem_append.mp (hMIn p hpM) with h1 | h2
                  · exact List.mem_append_left _ (hInOldC' p h1)
                  · exact List.mem_append_right _ (List.mem_append_left _ h2)
                · exact List.mem_append_right _ (List.mem_append_right _ hpT)
              · intro p hp; exact hResSubC' p (hResSubM p hp)
              · intro p hpNot
                have hpNotC : p ∉ c.pages := fun hIn => hpNot (List.mem_append_left _ hIn)
                have hpNotC'C2 : p ∉ c'.pages ++ c2.pages := by
                  intro hIn
                  rcases List.mem_append.mp hIn with h1 | h2
                  · exact hpNotC (hInOldC' p h1)
                  · exact hpNot (List.mem_append_right _ (List.mem_append_left _ h2))
                rw [hOutIffM p hpNotC'C2, hOutIffC' p hpNotC]
          | pair l' sep' r' st'' =>
              rcases hReb with ⟨hSep', hStrictOrEq, hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
              have hSep'Hi : tableKeyInBounds lo hi sep' = true := by
                apply tableKeyInBounds_mono_hi _ hSep'
                cases hi with
                | none => trivial
                | some u =>
                    simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck2
                    exact hck2.2
              have hSep'LtCk2 : compareRowid sep' ck2 = .lt := by
                rcases hStrictOrEq with hStr | rfl
                · exact hStr
                · simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck2
                  exact cmp_lt_of_gt compareRowid_lawful hck2.1
              have hck2Lo : tableKeyInBounds (some sep') hi ck2 = true := by
                simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck2 ⊢
                exact ⟨cmp_gt_of_lt compareRowid_lawful hSep'LtCk2, hck2.2⟩
              simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_assoc]
              have hTailSub' : ∀ p, p ∈ TableTree.cellsPages rest ++ r.pages → p ∈ st''.reserved := by
                intro p hp
                have hpNotC : p ∉ c.pages :=
                  fun hIn => hNd1.2.2 p hIn p (List.mem_append_right _ hp) rfl
                exact (hOutIffC' p hpNotC).mpr (hTailSub p hp)
              refine ⟨⟨hSep'Hi, hL', hck2Lo, hR', hrest⟩, ?_, hOwn', ?_, ?_, ?_, hResSubC', ?_⟩
              · rw [← List.append_assoc, hAbsLR', List.append_assoc]
                simpa [List.append_assoc] using hAbsErase
              · rw [← List.append_assoc]
                apply nodup_append_new hNdLR' hNd2.2.1
                intro q hqLR hqT
                rcases List.mem_append.mp (hLRIn q hqLR) with h1 | h2
                · exact hNd1.2.2 q (hInOldC' q h1) q (List.mem_append_right _ hqT) rfl
                · exact hNd2.2.2 q h2 q hqT rfl
              · intro p hp
                rw [← List.append_assoc] at hp
                rcases List.mem_append.mp hp with hpLR | hpT
                · exact hSubC'C2 p (hLRIn p hpLR)
                · exact hTailSub' p hpT
              · intro p hp
                rw [← List.append_assoc] at hp
                rcases List.mem_append.mp hp with hpLR | hpT
                · rcases List.mem_append.mp (hLRIn p hpLR) with h1 | h2
                  · exact List.mem_append_left _ (hInOldC' p h1)
                  · exact List.mem_append_right _ (List.mem_append_left _ h2)
                · exact List.mem_append_right _ (List.mem_append_right _ hpT)
              · intro p hpNot
                exact hOutIffC' p (fun hIn => hpNot (List.mem_append_left _ hIn))
        · simp only [hLe, Bool.false_eq_true, ↓reduceIte]
          have hGt : compareRowid k ck = .gt := by
            cases hCmp : compareRowid k ck with
            | lt => simp [hCmp] at hLe
            | eq => simp [hCmp] at hLe
            | gt => rfl
          have hTailCells : TableCellsInv (some ck) hi h ((c2, ck2) :: rest) r := by
            simp only [TableCellsInv]; exact ⟨hck2, hc2, hrest⟩
          have hTailSubAll : ∀ p, p ∈ TableTree.cellsPages ((c2, ck2) :: rest) ++ r.pages → p ∈ st.reserved := by
            intro p hp
            simp only [TableTree.cellsPages, List.append_assoc] at hp
            exact hSub p (List.mem_append_right _ hp)
          have hRec := deleteTableCells_spec (minFill := minFill) hCap ((c2, ck2) :: rest) r hTailCells hOwn
            (by simpa [TableTree.cellsPages, List.append_assoc] using hNd1.2.1) hTailSubAll (k := k)
          generalize hCall : deleteTableCells cap minFill ((c2, ck2) :: rest) r st k = res at hRec ⊢
          rcases res with ⟨rest', r', st'⟩
          rcases hRec with ⟨hRest', hAbsR', hOwn', hNdR', hSubR', hInOldR', hResSubR', hOutIffR'⟩
          simp only [TableDelCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
            List.append_assoc]
          refine ⟨⟨hck, hc, hRest'⟩, ?_, hOwn', ?_, ?_, ?_, hResSubR', ?_⟩
          · rw [orderedMap_erase_append_left compareRowid_lawful (table_all_lt_of_inv_lt hc hGt)]
            simpa [AbsTableCells, List.append_assoc] using congrArg (AbsTable c ++ ·) hAbsR'
          · apply nodup_append_new hNd1.1 hNdR'
            intro q hqC hqR'
            have hqIn := hInOldR' q hqR'
            simp only [TableTree.cellsPages, List.append_assoc] at hqIn
            exact hNd1.2.2 q hqC q hqIn rfl
          · intro p hp
            rcases List.mem_append.mp hp with hpC | hpR'
            · have hpNotTail : p ∉ TableTree.cellsPages ((c2, ck2) :: rest) ++ r.pages := by
                intro hIn
                simp only [TableTree.cellsPages, List.append_assoc] at hIn
                exact hNd1.2.2 p hpC p hIn rfl
              exact (hOutIffR' p hpNotTail).mpr (hCSub p hpC)
            · exact hSubR' p hpR'
          · intro p hp
            rcases List.mem_append.mp hp with hpC | hpR'
            · exact List.mem_append_left _ hpC
            · have hIn := hInOldR' p hpR'
              simp only [TableTree.cellsPages, List.append_assoc] at hIn
              exact List.mem_append_right _ hIn
          · intro p hpNot
            have hpNotTail : p ∉ TableTree.cellsPages ((c2, ck2) :: rest) ++ r.pages := by
              intro hIn
              simp only [TableTree.cellsPages, List.append_assoc] at hIn
              exact hpNot (List.mem_append_right _ hIn)
            exact hOutIffR' p hpNotTail
  termination_by sizeOf cells + sizeOf r
end

end VSqlite.Proofs.BTree
