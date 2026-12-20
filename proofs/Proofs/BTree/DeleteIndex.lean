/-
  Kernel-checked Lean 4 proofs for recursive Index B-Tree (`0x02`/`0x0A`) deletion
  and bottom-up rebalancing (`deleteIndexGo_spec`, `deleteIndexCells_spec`)
  (Phase 2.6 — Module 4b of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteIndexHelpers

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-- Post-condition for `deleteIndexGo`. -/
def IndexDelGoPost (lo hi : Option IndexKey) (h : Nat) (t : IndexTree) (st : OwnershipState)
    (k : IndexKey) (res : IndexTree × OwnershipState) : Prop :=
  let (t', st') := res
  IndexTreeInv lo hi h t' ∧
  AbsIndex t' = OrderedMap.erase compareRecordBinary k (AbsIndex t) ∧
  OwnershipInv st'.pageCount st'.reserved st'.free ∧
  t'.pages.Nodup ∧
  (∀ p, p ∈ t'.pages → p ∈ st'.reserved) ∧
  (∀ p, p ∈ t'.pages → p ∈ t.pages) ∧
  (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
  (∀ p, p ∉ t.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved)) ∧
  t'.rootPage = t.rootPage

/-- Post-condition for `deleteIndexCells`. -/
def IndexDelCellsPost (lo hi : Option IndexKey) (h : Nat) (cells : List (IndexTree × IndexKey))
    (r : IndexTree) (st : OwnershipState) (k : IndexKey)
    (res : List (IndexTree × IndexKey) × IndexTree × OwnershipState) : Prop :=
  let (cells', r', st') := res
  IndexCellsInv lo hi h cells' r' ∧
  AbsIndexCells cells' ++ AbsIndex r' =
    OrderedMap.erase compareRecordBinary k (AbsIndexCells cells ++ AbsIndex r) ∧
  OwnershipInv st'.pageCount st'.reserved st'.free ∧
  (IndexTree.cellsPages cells' ++ r'.pages).Nodup ∧
  (∀ p, p ∈ IndexTree.cellsPages cells' ++ r'.pages → p ∈ st'.reserved) ∧
  (∀ p, p ∈ IndexTree.cellsPages cells' ++ r'.pages → p ∈ IndexTree.cellsPages cells ++ r.pages) ∧
  (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
  (∀ p, p ∉ IndexTree.cellsPages cells ++ r.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved))

mutual
  theorem deleteIndexGo_spec {cap minFill : Nat} (hCap : 2 ≤ cap)
      (t : IndexTree) {lo hi : Option IndexKey} {h : Nat} {st : OwnershipState} {k : IndexKey}
      (hTree : IndexTreeInv lo hi h t)
      (hNe : t.height > 0 → IndexNonEmptyLeaves t)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : t.pages.Nodup)
      (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
      IndexDelGoPost lo hi h t st k (deleteIndexGo cap minFill t st k) := by
    match t with
    | .leaf p entries =>
        cases h with
        | succ _ => simp [IndexTreeInv] at hTree
        | zero =>
            simp only [IndexTreeInv] at hTree
            simp only [deleteIndexGo, IndexDelGoPost, IndexTreeInv, AbsIndex, IndexTree.rootPage]
            exact ⟨indexLeafEntriesValid_erase hTree k,
              eraseIndexKey_map_eq_orderedMap_erase k entries, hOwn, hNd, hSub,
              (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial), trivial⟩
    | .interior p cells r =>
        cases h with
        | zero => simp [IndexTreeInv] at hTree
        | succ h' =>
            simp only [IndexTreeInv] at hTree
            have hNeInt : IndexNonEmptyLeaves (.interior p cells r) := hNe (by simp [IndexTree.height])
            simp only [IndexNonEmptyLeaves] at hNeInt
            simp only [IndexTree.pages, List.cons_append, List.nodup_cons] at hNd
            rcases hNd with ⟨hpNotChildren, hChildrenNd⟩
            have hChildrenSub : ∀ q, q ∈ IndexTree.cellsPages cells ++ r.pages → q ∈ st.reserved :=
              fun q hq => hSub q (by simp only [IndexTree.pages, List.cons_append]; exact List.mem_cons_of_mem _ hq)
            have hRec := deleteIndexCells_spec (minFill := minFill) hCap cells r hTree
              hNeInt.1 hNeInt.2 hOwn hChildrenNd hChildrenSub (k := k)
            simp only [deleteIndexGo]
            generalize hCall : deleteIndexCells cap minFill cells r st k = res at hRec ⊢
            rcases res with ⟨cells', r', st'⟩
            rcases hRec with ⟨hCells', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
            have hpNotChildren' : p ∉ IndexTree.cellsPages cells' ++ r'.pages :=
              fun hIn => hpNotChildren (hInOld' p hIn)
            have hpRes' : p ∈ st'.reserved :=
              (hOutIff' p hpNotChildren).mpr (hSub p (by simp [IndexTree.pages]))
            simp only [IndexDelGoPost, IndexTreeInv, AbsIndex, IndexTree.rootPage]
            refine ⟨hCells', hAbs', hOwn', ?_, ?_, ?_, hResSub', ?_, trivial⟩
            · simp only [IndexTree.pages, List.cons_append, List.nodup_cons]
              exact ⟨hpNotChildren', hNd'⟩
            · intro q hq
              simp only [IndexTree.pages, List.cons_append, List.mem_cons] at hq
              rcases hq with rfl | hqC
              · exact hpRes'
              · exact hSub' q hqC
            · intro q hq
              simp only [IndexTree.pages, List.cons_append, List.mem_cons] at hq ⊢
              rcases hq with rfl | hqC
              · exact Or.inl rfl
              · exact Or.inr (hInOld' q hqC)
            · intro q hqNot
              have hqNotC : q ∉ IndexTree.cellsPages cells ++ r.pages :=
                fun hIn => hqNot (by simp only [IndexTree.pages, List.cons_append]; exact List.mem_cons_of_mem _ hIn)
              exact hOutIff' q hqNotC
  termination_by sizeOf t

  theorem deleteIndexCells_spec {cap minFill : Nat} (hCap : 2 ≤ cap)
      (cells : List (IndexTree × IndexKey)) (r : IndexTree)
      {lo hi : Option IndexKey} {h : Nat} {st : OwnershipState} {k : IndexKey}
      (hCells : IndexCellsInv lo hi h cells r)
      (hNeC : IndexCellsNonEmpty cells)
      (hNeR : IndexNonEmptyLeaves r)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : (IndexTree.cellsPages cells ++ r.pages).Nodup)
      (hSub : ∀ p, p ∈ IndexTree.cellsPages cells ++ r.pages → p ∈ st.reserved) :
      IndexDelCellsPost lo hi h cells r st k (deleteIndexCells cap minFill cells r st k) := by
    match cells with
    | [] =>
        simp only [IndexCellsInv] at hCells
        simp only [IndexTree.cellsPages, List.nil_append] at hNd hSub
        have hRec := deleteIndexGo_spec (minFill := minFill) hCap r hCells (fun _ => hNeR) hOwn hNd hSub (k := k)
        simp only [deleteIndexCells]
        generalize hCall : deleteIndexGo cap minFill r st k = res at hRec ⊢
        rcases res with ⟨r', st'⟩
        rcases hRec with ⟨hR', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff', _⟩
        simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
          List.nil_append]
        exact ⟨hR', hAbs', hOwn', hNd', hSub', hInOld', hResSub', hOutIff'⟩
    | [(c, ck)] =>
        simp only [IndexCellsInv] at hCells
        rcases hCells with ⟨hck, hc, hr⟩
        simp only [IndexCellsNonEmpty] at hNeC
        simp only [IndexTree.cellsPages, List.append_nil] at hNd hSub
        have hNdParts := List.nodup_append.mp hNd
        have hCSub : ∀ p, p ∈ c.pages → p ∈ st.reserved := fun p hp => hSub p (List.mem_append_left _ hp)
        have hRSub : ∀ p, p ∈ r.pages → p ∈ st.reserved := fun p hp => hSub p (List.mem_append_right _ hp)
        simp only [deleteIndexCells]
        cases hCmp : compareRecordBinary k ck with
        | eq =>
            rcases extractMaxIndex_spec hc hNeC.1 with ⟨pred, c', hEx, hPredIn, hc', hAbsC', hPagesC'⟩
            simp only [hEx]
            have hPredHi : indexKeyInBounds lo hi pred = true := by
              apply indexKeyInBounds_mono_hi _ hPredIn
              cases hi with
              | none => trivial
              | some u =>
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                  dsimp only; rw [hck.2]; decide
            have hr' : IndexTreeInv (some pred) hi h r := by
              apply indexTreeInv_mono_lo _ hr
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hPredIn
              have hGt := cmp_gt_of_lt compareRecordBinary_lawful hPredIn.2
              dsimp only; rw [hGt]; decide
            have hNdC'R : (c'.pages ++ r.pages).Nodup := by rw [hPagesC']; exact hNd
            have hSubC'R : ∀ p, p ∈ c'.pages ++ r.pages → p ∈ st.reserved := by rw [hPagesC']; exact hSub
            have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hPredHi hc' hr' hOwn hNdC'R hSubC'R
            have hAbsErase : AbsIndex c' ++ [(pred, ())] ++ AbsIndex r =
                OrderedMap.erase compareRecordBinary k (AbsIndex c ++ [(ck, ())] ++ AbsIndex r) := by
              rw [hAbsC', List.append_assoc,
                orderedMap_erase_append_left compareRecordBinary_lawful
                  (index_all_lt_of_inv_lt hc (by simp [hCmp]))]
              simp only [List.singleton_append, OrderedMap.erase, hCmp]
            generalize hRCall : rebalanceIndexPair cap minFill c' pred r st = reb at hReb ⊢
            cases reb with
            | merged m st'' =>
                rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.nil_append, List.append_nil]
                refine ⟨hM, by rw [hAbsM, hAbsErase], hOwn'', hNdM, hSubM,
                  (fun p hp => by rw [← hPagesC']; exact hMIn p hp), hResSubM,
                  (fun p hpNot => hOutIffM p (by rwa [hPagesC']))⟩
            | pair l' sep' r' st'' =>
                rcases hReb with ⟨hSep', hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_nil]
                refine ⟨⟨hSep', hL', hR'⟩, by rw [hAbsLR', hAbsErase], hOwn, hNdLR',
                  (fun p hp => hSubC'R p (hLRIn p hp)),
                  (fun p hp => by rw [← hPagesC']; exact hLRIn p hp),
                  (fun _ hp => hp), (fun _ _ => trivial)⟩
        | lt =>
            have hRec := deleteIndexGo_spec (minFill := minFill) hCap c hc (fun _ => hNeC.1) hOwn hNdParts.1 hCSub (k := k)
            generalize hCall : deleteIndexGo cap minFill c st k = res at hRec ⊢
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
            have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hck hc' hr hOwn' hNdC'R hSubC'R
            have hRightGt : ∀ e ∈ [(ck, ())] ++ AbsIndex r, compareRecordBinary e.1 k = .gt := by
              intro e he
              simp only [List.singleton_append, List.mem_cons] at he
              rcases he with rfl | heR
              · exact cmp_gt_of_lt compareRecordBinary_lawful hCmp
              · exact index_all_gt_of_inv_gt hr (by simp [hCmp]) e heR
            have hAbsErase : AbsIndex c' ++ [(ck, ())] ++ AbsIndex r =
                OrderedMap.erase compareRecordBinary k (AbsIndex c ++ [(ck, ())] ++ AbsIndex r) := by
              rw [List.append_assoc, List.append_assoc (AbsIndex c),
                orderedMap_erase_append_right compareRecordBinary_lawful hRightGt, hAbsC']
            generalize hRCall : rebalanceIndexPair cap minFill c' ck r st' = reb at hReb ⊢
            cases reb with
            | merged m st'' =>
                rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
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
                  rw [hOutIffM p hpNotC'R, hOutIffC' p (fun hIn => hpNot (List.mem_append_left _ hIn))]
            | pair l' sep' r' st'' =>
                rcases hReb with ⟨hSep', hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_nil]
                refine ⟨⟨hSep', hL', hR'⟩, by rw [hAbsLR', hAbsErase], hOwn', hNdLR', ?_, ?_, hResSubC', ?_⟩
                · intro p hp; exact hSubC'R p (hLRIn p hp)
                · intro p hp
                  rcases List.mem_append.mp (hLRIn p hp) with h1 | h2
                  · exact List.mem_append_left _ (hInOldC' p h1)
                  · exact List.mem_append_right _ h2
                · intro p hpNot
                  exact hOutIffC' p (fun hIn => hpNot (List.mem_append_left _ hIn))
        | gt =>
            have hRec := deleteIndexGo_spec (minFill := minFill) hCap r hr (fun _ => hNeR) hOwn hNdParts.2.1 hRSub (k := k)
            generalize hCall : deleteIndexGo cap minFill r st k = res at hRec ⊢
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
            have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hck hc hr' hOwn' hNdCR' hSubCR'
            have hLeftLt : ∀ e ∈ AbsIndex c ++ [(ck, ())], compareRecordBinary e.1 k = .lt := by
              intro e he
              rcases List.mem_append.mp he with heC | heCk
              · exact index_all_lt_of_inv_lt hc (by simp [hCmp]) e heC
              · simp only [List.mem_singleton] at heCk
                rw [heCk]
                exact cmp_lt_of_gt compareRecordBinary_lawful hCmp
            have hAbsErase : AbsIndex c ++ [(ck, ())] ++ AbsIndex r' =
                OrderedMap.erase compareRecordBinary k (AbsIndex c ++ [(ck, ())] ++ AbsIndex r) := by
              rw [orderedMap_erase_append_left compareRecordBinary_lawful hLeftLt, hAbsR']
            generalize hRCall : rebalanceIndexPair cap minFill c ck r' st' = reb at hReb ⊢
            cases reb with
            | merged m st'' =>
                rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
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
                  rw [hOutIffM p hpNotCR', hOutIffR' p (fun hIn => hpNot (List.mem_append_right _ hIn))]
            | pair l' sep' r' st'' =>
                rcases hReb with ⟨hSep', hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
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
        simp only [IndexCellsInv] at hCells
        rcases hCells with ⟨hck, hc, hck2, hc2, hrest⟩
        simp only [IndexCellsNonEmpty] at hNeC
        rcases hNeC with ⟨hNe1, hNe2, hNeRest⟩
        simp only [IndexTree.cellsPages, List.append_assoc] at hNd hSub
        have hNd1 := List.nodup_append.mp hNd
        have hNd2 := List.nodup_append.mp hNd1.2.1
        have hCSub : ∀ p, p ∈ c.pages → p ∈ st.reserved := fun p hp => hSub p (List.mem_append_left _ hp)
        have hC2Sub : ∀ p, p ∈ c2.pages → p ∈ st.reserved :=
          fun p hp => hSub p (List.mem_append_right _ (List.mem_append_left _ hp))
        have hTailSub : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
          fun p hp => hSub p (List.mem_append_right _ (List.mem_append_right _ hp))
        have hckInCk2 : indexKeyInBounds lo (some ck2) ck = true := by
          simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck hck2 ⊢
          exact ⟨hck.1, cmp_lt_of_gt compareRecordBinary_lawful hck2.1⟩
        have hck2InLoHi : indexKeyInBounds lo hi ck2 = true := by
          apply indexKeyInBounds_mono_lo _ hck2
          cases lo with
          | none => trivial
          | some l =>
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
              dsimp only; rw [hck.1]; decide
        simp only [deleteIndexCells]
        cases hCmp : compareRecordBinary k ck with
        | eq =>
            rcases extractMaxIndex_spec hc hNe1 with ⟨pred, c', hEx, hPredIn, hc', hAbsC', hPagesC'⟩
            simp only [hEx]
            have hPredInCk2 : indexKeyInBounds lo (some ck2) pred = true := by
              apply indexKeyInBounds_mono_hi _ hPredIn
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hckInCk2
              dsimp only; rw [hckInCk2.2]; decide
            have hc2' : IndexTreeInv (some pred) (some ck2) h c2 := by
              apply indexTreeInv_mono_lo _ hc2
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hPredIn
              have hGt := cmp_gt_of_lt compareRecordBinary_lawful hPredIn.2
              dsimp only; rw [hGt]; decide
            have hNdC'C2 : (c'.pages ++ c2.pages).Nodup := by
              rw [hPagesC']
              exact nodup_append_new hNd1.1 hNd2.1 (fun q hqC hqC2 =>
                hNd1.2.2 q hqC q (List.mem_append_left _ hqC2) rfl)
            have hSubC'C2 : ∀ p, p ∈ c'.pages ++ c2.pages → p ∈ st.reserved := by
              rw [hPagesC']
              intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · exact hCSub p h1
              · exact hC2Sub p h2
            have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hPredInCk2 hc' hc2' hOwn hNdC'C2 hSubC'C2
            have hAbsErase : (AbsIndex c' ++ [(pred, ())] ++ AbsIndex c2) ++ ([(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r) =
                OrderedMap.erase compareRecordBinary k
                  (AbsIndex c ++ [(ck, ())] ++ (AbsIndex c2 ++ [(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r)) := by
              rw [hAbsC', List.append_assoc (AbsIndex c), List.append_assoc (AbsIndex c),
                orderedMap_erase_append_left compareRecordBinary_lawful
                  (index_all_lt_of_inv_lt hc (by simp [hCmp]))]
              simp only [List.singleton_append, OrderedMap.erase, hCmp, List.append_assoc]
            generalize hRCall : rebalanceIndexPair cap minFill c' pred c2 st = reb at hReb ⊢
            cases reb with
            | merged m st'' =>
                rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc]
                have hTailSub'' : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st''.reserved := by
                  intro p hp
                  have hpNotC'C2 : p ∉ c'.pages ++ c2.pages := by
                    rw [hPagesC', List.mem_append]
                    rintro (h1 | h2)
                    · exact hNd1.2.2 p h1 p (List.mem_append_right _ hp) rfl
                    · exact hNd2.2.2 p h2 p hp rfl
                  exact (hOutIffM p hpNotC'C2).mpr (hTailSub p hp)
                refine ⟨⟨hck2InLoHi, hM, hrest⟩, ?_, hOwn'', ?_, ?_, ?_, hResSubM, ?_⟩
                · rw [hAbsM]; simpa [List.append_assoc] using hAbsErase
                · apply nodup_append_new hNdM hNd2.2.1
                  intro q hqM hqT
                  have hIn := hMIn q hqM
                  rw [hPagesC', List.mem_append] at hIn
                  rcases hIn with h1 | h2
                  · exact hNd1.2.2 q h1 q (List.mem_append_right _ hqT) rfl
                  · exact hNd2.2.2 q h2 q hqT rfl
                · intro p hp
                  rcases List.mem_append.mp hp with hpM | hpT
                  · exact hSubM p hpM
                  · exact hTailSub'' p hpT
                · intro p hp
                  rcases List.mem_append.mp hp with hpM | hpT
                  · have hIn := hMIn p hpM
                    rw [hPagesC', List.mem_append] at hIn
                    rcases hIn with h1 | h2
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_right _ (List.mem_append_left _ h2)
                  · exact List.mem_append_right _ (List.mem_append_right _ hpT)
                · intro p hpNot
                  have hpNotC'C2 : p ∉ c'.pages ++ c2.pages := by
                    rw [hPagesC', List.mem_append]
                    rintro (h1 | h2)
                    · exact hpNot (List.mem_append_left _ h1)
                    · exact hpNot (List.mem_append_right _ (List.mem_append_left _ h2))
                  exact hOutIffM p hpNotC'C2
            | pair l' sep' r' st'' =>
                rcases hReb with ⟨hSep', hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
                have hSep'Hi : indexKeyInBounds lo hi sep' = true := by
                  apply indexKeyInBounds_mono_hi _ hSep'
                  cases hi with
                  | none => trivial
                  | some u =>
                      simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck2
                      dsimp only; rw [hck2.2]; decide
                have hck2Lo : indexKeyInBounds (some sep') hi ck2 = true := by
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep' hck2 ⊢
                  exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hSep'.2, hck2.2⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc]
                refine ⟨⟨hSep'Hi, hL', hck2Lo, hR', hrest⟩, ?_, hOwn, ?_, ?_, ?_, (fun _ hp => hp), (fun _ _ => trivial)⟩
                · have h1 : AbsIndex l' ++ ([(sep', ())] ++ (AbsIndex r' ++ ([(ck2, ())] ++ (AbsIndexCells rest ++ AbsIndex r)))) =
                      (AbsIndex l' ++ [(sep', ())] ++ AbsIndex r') ++ ([(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r) := by
                    simp [List.append_assoc]
                  rw [h1, hAbsLR']; simpa [List.append_assoc] using hAbsErase
                · rw [← List.append_assoc]
                  apply nodup_append_new hNdLR' hNd2.2.1
                  intro q hqLR hqT
                  have hIn := hLRIn q hqLR
                  rw [hPagesC', List.mem_append] at hIn
                  rcases hIn with h1 | h2
                  · exact hNd1.2.2 q h1 q (List.mem_append_right _ hqT) rfl
                  · exact hNd2.2.2 q h2 q hqT rfl
                · intro p hp
                  rw [← List.append_assoc] at hp
                  rcases List.mem_append.mp hp with hpLR | hpT
                  · exact hSubC'C2 p (hLRIn p hpLR)
                  · exact hTailSub p hpT
                · intro p hp
                  rw [← List.append_assoc] at hp
                  rcases List.mem_append.mp hp with hpLR | hpT
                  · have hIn := hLRIn p hpLR
                    rw [hPagesC', List.mem_append] at hIn
                    rcases hIn with h1 | h2
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_right _ (List.mem_append_left _ h2)
                  · exact List.mem_append_right _ (List.mem_append_right _ hpT)
        | lt =>
            have hRec := deleteIndexGo_spec (minFill := minFill) hCap c hc (fun _ => hNe1) hOwn hNd1.1 hCSub (k := k)
            generalize hCall : deleteIndexGo cap minFill c st k = res at hRec ⊢
            rcases res with ⟨c', st'⟩
            rcases hRec with ⟨hc', hAbsC', hOwn', hNdC', hSubC', hInOldC', hResSubC', hOutIffC', _⟩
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
            have hReb := rebalanceIndexPair_spec (minFill := minFill) hCap hckInCk2 hc' hc2 hOwn' hNdC'C2 hSubC'C2
            have hTailGt : ∀ e ∈ [(ck, ())] ++ (AbsIndexCells ((c2, ck2) :: rest) ++ AbsIndex r),
                compareRecordBinary e.1 k = .gt := by
              intro e he
              simp only [List.singleton_append, List.mem_cons] at he
              rcases he with rfl | heT
              · exact cmp_gt_of_lt compareRecordBinary_lawful hCmp
              · exact index_cells_all_gt_of_inv_gt (by simp only [IndexCellsInv]; exact ⟨hck2, hc2, hrest⟩) (by simp [hCmp]) e heT
            have hAbsErase : (AbsIndex c' ++ [(ck, ())] ++ AbsIndex c2) ++ ([(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r) =
                OrderedMap.erase compareRecordBinary k
                  (AbsIndex c ++ [(ck, ())] ++ (AbsIndex c2 ++ [(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r)) := by
              have h1 : AbsIndex c ++ [(ck, ())] ++ (AbsIndex c2 ++ [(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r) =
                  AbsIndex c ++ ([(ck, ())] ++ (AbsIndexCells ((c2, ck2) :: rest) ++ AbsIndex r)) := by
                simp [AbsIndexCells, List.append_assoc]
              rw [h1, orderedMap_erase_append_right compareRecordBinary_lawful hTailGt, hAbsC']
              simp [AbsIndexCells, List.append_assoc]
            generalize hRCall : rebalanceIndexPair cap minFill c' ck c2 st' = reb at hReb ⊢
            cases reb with
            | merged m st'' =>
                rcases hReb with ⟨hM, hAbsM, hOwn'', hNdM, hSubM, hMIn, hResSubM, hOutIffM⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc]
                have hTailSub'' : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st''.reserved := by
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
                · rw [hAbsM]; simpa [List.append_assoc] using hAbsErase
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
                rcases hReb with ⟨hSep', hL', hR', hAbsLR', rfl, hNdLR', hLRIn⟩
                have hSep'Hi : indexKeyInBounds lo hi sep' = true := by
                  apply indexKeyInBounds_mono_hi _ hSep'
                  cases hi with
                  | none => trivial
                  | some u =>
                      simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck2
                      dsimp only; rw [hck2.2]; decide
                have hck2Lo : indexKeyInBounds (some sep') hi ck2 = true := by
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep' hck2 ⊢
                  exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hSep'.2, hck2.2⟩
                simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc]
                have hTailSub' : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st''.reserved := by
                  intro p hp
                  have hpNotC : p ∉ c.pages :=
                    fun hIn => hNd1.2.2 p hIn p (List.mem_append_right _ hp) rfl
                  exact (hOutIffC' p hpNotC).mpr (hTailSub p hp)
                refine ⟨⟨hSep'Hi, hL', hck2Lo, hR', hrest⟩, ?_, hOwn', ?_, ?_, ?_, hResSubC', ?_⟩
                · have h1 : AbsIndex l' ++ ([(sep', ())] ++ (AbsIndex r' ++ ([(ck2, ())] ++ (AbsIndexCells rest ++ AbsIndex r)))) =
                      (AbsIndex l' ++ [(sep', ())] ++ AbsIndex r') ++ ([(ck2, ())] ++ AbsIndexCells rest ++ AbsIndex r) := by
                    simp [List.append_assoc]
                  rw [h1, hAbsLR']; simpa [List.append_assoc] using hAbsErase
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
        | gt =>
            have hTailCells : IndexCellsInv (some ck) hi h ((c2, ck2) :: rest) r := by
              simp only [IndexCellsInv]; exact ⟨hck2, hc2, hrest⟩
            have hTailNe : IndexCellsNonEmpty ((c2, ck2) :: rest) := by
              simp only [IndexCellsNonEmpty]; exact ⟨hNe2, hNeRest⟩
            have hTailSubAll : ∀ p, p ∈ IndexTree.cellsPages ((c2, ck2) :: rest) ++ r.pages → p ∈ st.reserved := by
              intro p hp
              simp only [IndexTree.cellsPages, List.append_assoc] at hp
              exact hSub p (List.mem_append_right _ hp)
            have hRec := deleteIndexCells_spec (minFill := minFill) hCap ((c2, ck2) :: rest) r hTailCells
              hTailNe hNeR hOwn (by simpa [IndexTree.cellsPages, List.append_assoc] using hNd1.2.1) hTailSubAll (k := k)
            generalize hCall : deleteIndexCells cap minFill ((c2, ck2) :: rest) r st k = res at hRec ⊢
            rcases res with ⟨rest', r', st'⟩
            rcases hRec with ⟨hRest', hAbsR', hOwn', hNdR', hSubR', hInOldR', hResSubR', hOutIffR'⟩
            have hLeftLt : ∀ e ∈ AbsIndex c ++ [(ck, ())], compareRecordBinary e.1 k = .lt := by
              intro e he
              rcases List.mem_append.mp he with heC | heCk
              · exact index_all_lt_of_inv_lt hc (by simp [hCmp]) e heC
              · simp only [List.mem_singleton] at heCk
                rw [heCk]
                exact cmp_lt_of_gt compareRecordBinary_lawful hCmp
            simp only [IndexDelCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
              List.append_assoc]
            refine ⟨⟨hck, hc, hRest'⟩, ?_, hOwn', ?_, ?_, ?_, hResSubR', ?_⟩
            · have h1 : AbsIndex c ++ ([(ck, ())] ++ (AbsIndex c2 ++ ([(ck2, ())] ++ (AbsIndexCells rest ++ AbsIndex r)))) =
                  (AbsIndex c ++ [(ck, ())]) ++ (AbsIndexCells ((c2, ck2) :: rest) ++ AbsIndex r) := by
                simp [AbsIndexCells, List.append_assoc]
              rw [h1, orderedMap_erase_append_left compareRecordBinary_lawful hLeftLt, ← hAbsR']
              simp [List.append_assoc]
            · apply nodup_append_new hNd1.1 hNdR'
              intro q hqC hqR'
              have hqIn := hInOldR' q hqR'
              simp only [IndexTree.cellsPages, List.append_assoc] at hqIn
              exact hNd1.2.2 q hqC q hqIn rfl
            · intro p hp
              rcases List.mem_append.mp hp with hpC | hpR'
              · have hpNotTail : p ∉ IndexTree.cellsPages ((c2, ck2) :: rest) ++ r.pages := by
                  intro hIn
                  simp only [IndexTree.cellsPages, List.append_assoc] at hIn
                  exact hNd1.2.2 p hpC p hIn rfl
                exact (hOutIffR' p hpNotTail).mpr (hCSub p hpC)
              · exact hSubR' p hpR'
            · intro p hp
              rcases List.mem_append.mp hp with hpC | hpR'
              · exact List.mem_append_left _ hpC
              · have hIn := hInOldR' p hpR'
                simp only [IndexTree.cellsPages, List.append_assoc] at hIn
                exact List.mem_append_right _ hIn
            · intro p hpNot
              have hpNotTail : p ∉ IndexTree.cellsPages ((c2, ck2) :: rest) ++ r.pages := by
                intro hIn
                simp only [IndexTree.cellsPages, List.append_assoc] at hIn
                exact hpNot (List.mem_append_right _ hIn)
              exact hOutIffR' p hpNotTail
  termination_by sizeOf cells + sizeOf r
end

end VSqlite.Proofs.BTree
