/-
  Kernel-checked Lean 4 proofs for Index B-Tree sibling rebalancing (merge &
  redistribution) and root shrinkage (`rebalanceIndexPair_spec`,
  `shrinkIndexRoot_spec`) (Phase 2.6 — Module 2b of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteLeaf
import Proofs.BTree.InsertTreeHelpers

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Index Interior Cell-List Append & Split Helpers -/

private theorem absIndexCells_append (xs ys : List (IndexTree × IndexKey)) :
    AbsIndexCells (xs ++ ys) = AbsIndexCells xs ++ AbsIndexCells ys := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, k⟩
      simp only [List.cons_append, AbsIndexCells, ih, List.append_assoc]

private theorem indexCellsPages_append (xs ys : List (IndexTree × IndexKey)) :
    IndexTree.cellsPages (xs ++ ys) = IndexTree.cellsPages xs ++ IndexTree.cellsPages ys := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, _⟩
      simp only [List.cons_append, IndexTree.cellsPages, ih, List.append_assoc]

private theorem indexCellsInv_append {lo hi : Option IndexKey} {h : Nat} {sep : IndexKey}
    {cL cR : List (IndexTree × IndexKey)} {rL rR : IndexTree}
    (hSep : indexKeyInBounds lo hi sep = true)
    (hL : IndexCellsInv lo (some sep) h cL rL)
    (hR : IndexCellsInv (some sep) hi h cR rR) :
    IndexCellsInv lo hi h (cL ++ [(rL, sep)] ++ cR) rR := by
  induction cL generalizing lo with
  | nil =>
      simp only [List.nil_append, List.singleton_append, IndexCellsInv] at hL ⊢
      exact ⟨hSep, hL, hR⟩
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [IndexCellsInv] at hL
      rcases hL with ⟨hck, hc, hrest⟩
      have hckHi : indexKeyInBounds lo hi ck = true := by
        apply indexKeyInBounds_mono_hi _ hck
        cases hi with
        | none => trivial
        | some u =>
            simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep
            dsimp only; rw [hSep.2]; decide
      have hSepLo : indexKeyInBounds (some ck) hi sep = true := by
        simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck hSep ⊢
        exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hck.2, hSep.2⟩
      simp only [List.cons_append, IndexCellsInv]
      exact ⟨hckHi, hc, ih hSepLo hrest⟩

private theorem splitIndexInteriorCells_del_spec {lo hi : Option IndexKey} {h : Nat}
    {pL pR : Nat} {cells : List (IndexTree × IndexKey)} {right : IndexTree} {mid : Nat}
    (hInv : IndexCellsInv lo hi h cells right)
    (hMidLt : mid < cells.length) :
    let (lTree, sep, rTree) := splitIndexInteriorCells pL pR cells right mid
    indexKeyInBounds lo hi sep = true ∧
    IndexTreeInv lo (some sep) (h + 1) lTree ∧
    IndexTreeInv (some sep) hi (h + 1) rTree ∧
    AbsIndex lTree ++ [(sep, ())] ++ AbsIndex rTree = AbsIndexCells cells ++ AbsIndex right ∧
    lTree.pages.tail ++ rTree.pages.tail = IndexTree.cellsPages cells ++ right.pages ∧
    lTree.rootPage = pL ∧ rTree.rootPage = pR := by
  induction cells generalizing lo mid with
  | nil => simp at hMidLt
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [IndexCellsInv] at hInv
      rcases hInv with ⟨hck, hc, hrest⟩
      cases mid with
      | zero =>
          simp only [splitIndexInteriorCells, List.take_zero, List.drop_zero,
            IndexTreeInv, IndexCellsInv, AbsIndex, AbsIndexCells, IndexTree.pages,
            IndexTree.cellsPages, IndexTree.rootPage, List.cons_append, List.tail_cons,
            List.nil_append, List.append_assoc]
          exact ⟨hck, hc, hrest, trivial, trivial, trivial, trivial⟩
      | succ m =>
          have hLt : m < rest.length := by simp at hMidLt; omega
          have hRec := ih hrest hLt
          simp only [splitIndexInteriorCells, List.take_succ_cons, List.drop_succ_cons] at hRec ⊢
          cases hDrop : rest.drop m with
          | nil =>
              have hLen : (rest.drop m).length = 0 := by rw [hDrop]; rfl
              rw [List.length_drop] at hLen; omega
          | cons midPair rightCells =>
              rcases midPair with ⟨midChild, sep⟩
              rw [hDrop] at hRec
              dsimp only at hRec ⊢
              rcases hRec with ⟨hSep, hL, hR, hAbs, hPages, _, _⟩
              have hSepLo : indexKeyInBounds lo hi sep = true := by
                apply indexKeyInBounds_mono_lo _ hSep
                cases lo with
                | none => trivial
                | some l =>
                    simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                    dsimp only; rw [hck.1]; decide
              have hckSep : indexKeyInBounds lo (some sep) ck = true := by
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck hSep ⊢
                exact ⟨hck.1, cmp_lt_of_gt compareRecordBinary_lawful hSep.1⟩
              simp only [IndexTreeInv, IndexCellsInv] at hL hR ⊢
              refine ⟨hSepLo, ⟨hckSep, hc, hL⟩, hR, ?_, ?_, rfl, rfl⟩
              · simp only [AbsIndex, AbsIndexCells, List.append_assoc] at hAbs ⊢
                rw [hAbs]
              · simp only [IndexTree.pages, IndexTree.cellsPages, List.cons_append,
                  List.tail_cons, List.append_assoc] at hPages ⊢
                rw [hPages]

/-! ### 2. `rebalanceIndexPair_spec` (`rebalance_preserves_map` + Invariants) -/

/-- Post-condition for `rebalanceIndexPair`. -/
def IndexRebalPost (lo hi : Option IndexKey) (h : Nat) (l r : IndexTree) (sep : IndexKey)
    (st : OwnershipState) : IndexRebalRes → Prop
  | .merged m st' =>
      IndexTreeInv lo hi h m ∧
      AbsIndex m = AbsIndex l ++ [(sep, ())] ++ AbsIndex r ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      m.pages.Nodup ∧
      (∀ p, p ∈ m.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ m.pages → p ∈ l.pages ++ r.pages) ∧
      (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
      (∀ p, p ∉ l.pages ++ r.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved))
  | .pair l' sep' r' st' =>
      indexKeyInBounds lo hi sep' = true ∧
      IndexTreeInv lo (some sep') h l' ∧
      IndexTreeInv (some sep') hi h r' ∧
      AbsIndex l' ++ [(sep', ())] ++ AbsIndex r' = AbsIndex l ++ [(sep, ())] ++ AbsIndex r ∧
      st' = st ∧
      (l'.pages ++ r'.pages).Nodup ∧
      (∀ p, p ∈ l'.pages ++ r'.pages → p ∈ l.pages ++ r.pages)

theorem rebalanceIndexPair_spec {cap minFill h : Nat} {lo hi : Option IndexKey}
    {l r : IndexTree} {sep : IndexKey} {st : OwnershipState}
    (hCap : 2 ≤ cap)
    (hSep : indexKeyInBounds lo hi sep = true)
    (hL : IndexTreeInv lo (some sep) h l)
    (hR : IndexTreeInv (some sep) hi h r)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : (l.pages ++ r.pages).Nodup)
    (hSub : ∀ p, p ∈ l.pages ++ r.pages → p ∈ st.reserved) :
    IndexRebalPost lo hi h l r sep st (rebalanceIndexPair cap minFill l sep r st) := by
  cases l with
  | leaf pL eL =>
      cases r with
      | interior _ _ _ =>
          cases h <;> simp [IndexTreeInv] at hL hR
      | leaf pR eR =>
          cases h with
          | succ _ => simp [IndexTreeInv] at hL
          | zero =>
              simp only [IndexTreeInv] at hL hR
              have hCombValid : indexLeafEntriesValid lo hi (eL ++ [sep] ++ eR) = true :=
                indexLeafEntriesValid_append_sep hSep hL hR
              have hCombAbs : AbsIndex (.leaf pL (eL ++ [sep] ++ eR)) =
                  AbsIndex (.leaf pL eL) ++ [(sep, ())] ++ AbsIndex (.leaf pR eR) := by
                simp [AbsIndex, List.map_append]
              simp only [rebalanceIndexPair]
              by_cases hFit : (eL ++ [sep] ++ eR).length ≤ cap
              · simp only [hFit, ↓reduceIte, IndexRebalPost, IndexTreeInv]
                have hpRRes : pR ∈ st.reserved :=
                  hSub pR (List.mem_append_right _ (by simp [IndexTree.pages]))
                have hFree := ownFree_spec st pR hOwn hpRRes
                have hpLNeR : pL ≠ pR := by
                  simp only [IndexTree.pages, List.singleton_append, List.nodup_cons,
                    List.mem_singleton] at hNd
                  exact hNd.1
                have hpLRes : pL ∈ st.reserved :=
                  hSub pL (List.mem_append_left _ (by simp [IndexTree.pages]))
                refine ⟨hCombValid, hCombAbs, hFree.1, by simp [IndexTree.pages], ?_, ?_, ?_, ?_⟩
                · intro p hp
                  simp only [IndexTree.pages, List.mem_singleton] at hp
                  rw [hp]
                  exact (hFree.2.2.2.2.2.1 pL).mpr ⟨hpLNeR, hpLRes⟩
                · intro p hp
                  simp only [IndexTree.pages, List.mem_singleton] at hp
                  rw [hp]
                  exact List.mem_append_left _ (by simp [IndexTree.pages])
                · intro p hp; exact ((hFree.2.2.2.2.2.1 p).mp hp).2
                · intro p hpNot
                  have hpNeR : p ≠ pR := fun hEq =>
                    hpNot (hEq ▸ List.mem_append_right _ (by simp [IndexTree.pages]))
                  rw [hFree.2.2.2.2.2.1 p]
                  exact ⟨fun h => h.2, fun h => ⟨hpNeR, h⟩⟩
              · simp only [hFit, ↓reduceIte]
                by_cases hUnder : eL.length < minFill ∨ eR.length < minFill
                · simp only [hUnder, ↓reduceIte, IndexRebalPost, IndexTreeInv, AbsIndex]
                  have hMidLt : (eL ++ [sep] ++ eR).length / 2 < (eL ++ [sep] ++ eR).length := by omega
                  have hSp := indexLeafEntriesValid_split hCombValid hMidLt
                  generalize hCall : splitIndexLeafEntries (eL ++ [sep] ++ eR)
                      ((eL ++ [sep] ++ eR).length / 2) = res at hSp ⊢
                  rcases res with ⟨left', sep', right'⟩
                  rcases hSp with ⟨hSep', hL', hR', hApp⟩
                  refine ⟨hSep', hL', hR', ?_, trivial, hNd, fun _ hp => hp⟩
                  have hMap : (left' ++ [sep'] ++ right').map (fun k => (k, ())) =
                      (eL ++ [sep] ++ eR).map (fun k => (k, ())) :=
                    congrArg (List.map (fun k => (k, ()))) (by simpa [List.append_assoc] using hApp)
                  simpa [List.map_append] using hMap
                · simp only [hUnder, ↓reduceIte, IndexRebalPost, IndexTreeInv]
                  exact ⟨hSep, hL, hR, trivial, trivial, hNd, fun _ hp => hp⟩
  | interior pL cL rL =>
      cases r with
      | leaf _ _ =>
          cases h <;> simp [IndexTreeInv] at hL hR
      | interior pR cR rR =>
          cases h with
          | zero => simp [IndexTreeInv] at hL
          | succ h' =>
              simp only [IndexTreeInv] at hL hR
              have hCombInv : IndexCellsInv lo hi h' (cL ++ [(rL, sep)] ++ cR) rR :=
                indexCellsInv_append hSep hL hR
              have hCombAbs : AbsIndexCells (cL ++ [(rL, sep)] ++ cR) ++ AbsIndex rR =
                  AbsIndex (.interior pL cL rL) ++ [(sep, ())] ++ AbsIndex (.interior pR cR rR) := by
                simp only [AbsIndex, absIndexCells_append, AbsIndexCells, List.append_nil,
                  List.append_assoc]
              have hCombPages : IndexTree.cellsPages (cL ++ [(rL, sep)] ++ cR) ++ rR.pages =
                  IndexTree.cellsPages cL ++ rL.pages ++ IndexTree.cellsPages cR ++ rR.pages := by
                simp only [indexCellsPages_append, IndexTree.cellsPages, List.append_nil,
                  List.append_assoc]
              have hNdParts := List.nodup_append.mp hNd
              simp only [IndexTree.pages, List.cons_append, List.nodup_cons] at hNdParts
              have hDisjLR : ∀ q, q ∈ IndexTree.cellsPages cL ++ rL.pages →
                  q ∉ IndexTree.cellsPages cR ++ rR.pages := fun q hqL hqR =>
                hNdParts.2.2 q (List.mem_cons_of_mem _ hqL) q (List.mem_cons_of_mem _ hqR) rfl
              simp only [rebalanceIndexPair]
              by_cases hFit : (cL ++ [(rL, sep)] ++ cR).length ≤ cap
              · simp only [hFit, ↓reduceIte, IndexRebalPost, IndexTreeInv]
                have hpRRes : pR ∈ st.reserved :=
                  hSub pR (List.mem_append_right _ (by simp [IndexTree.pages]))
                have hFree := ownFree_spec st pR hOwn hpRRes
                have hTailSub : ∀ p, p ∈ (IndexTree.interior pL (cL ++ [(rL, sep)] ++ cR) rR).pages →
                    p ∈ (IndexTree.interior pL cL rL).pages ++ (IndexTree.interior pR cR rR).pages ∧ p ≠ pR := by
                  intro p hp
                  simp only [IndexTree.pages, List.cons_append, hCombPages, List.mem_cons,
                    List.mem_append] at hp
                  rcases hp with hEqL | ((hp1 | hp2) | hp3) | hp4
                  · rw [hEqL]
                    refine ⟨List.mem_append_left _ (by simp [IndexTree.pages]), ?_⟩
                    exact fun hEq => hNdParts.2.2 pL (List.mem_cons_self ..) pR (List.mem_cons_self ..) hEq
                  · refine ⟨List.mem_append_left _ (by simp [IndexTree.pages, hp1]), ?_⟩
                    exact fun hEq => hNdParts.2.2 p (List.mem_cons_of_mem _ (List.mem_append_left _ hp1)) pR (List.mem_cons_self ..) hEq
                  · refine ⟨List.mem_append_left _ (by simp [IndexTree.pages, hp2]), ?_⟩
                    exact fun hEq => hNdParts.2.2 p (List.mem_cons_of_mem _ (List.mem_append_right _ hp2)) pR (List.mem_cons_self ..) hEq
                  · refine ⟨List.mem_append_right _ (by simp [IndexTree.pages, hp3]), ?_⟩
                    intro hEq; rw [hEq] at hp3; exact hNdParts.2.1.1 (List.mem_append_left _ hp3)
                  · refine ⟨List.mem_append_right _ (by simp [IndexTree.pages, hp4]), ?_⟩
                    intro hEq; rw [hEq] at hp4; exact hNdParts.2.1.1 (List.mem_append_right _ hp4)
                have hMergedNd : (IndexTree.interior pL (cL ++ [(rL, sep)] ++ cR) rR).pages.Nodup := by
                  simp only [IndexTree.pages, List.cons_append, hCombPages, List.nodup_cons]
                  refine ⟨?_, ?_⟩
                  · intro hIn
                    simp only [List.mem_append] at hIn
                    rcases hIn with ((h1 | h2) | h3) | h4
                    · exact hNdParts.1.1 (List.mem_append_left _ h1)
                    · exact hNdParts.1.1 (List.mem_append_right _ h2)
                    · exact hNdParts.2.2 pL (List.mem_cons_self ..) pL (List.mem_cons_of_mem _ (List.mem_append_left _ h3)) rfl
                    · exact hNdParts.2.2 pL (List.mem_cons_self ..) pL (List.mem_cons_of_mem _ (List.mem_append_right _ h4)) rfl
                  · rw [List.append_assoc]
                    exact nodup_append_new hNdParts.1.2 hNdParts.2.1.2 hDisjLR
                refine ⟨hCombInv, hCombAbs, hFree.1, hMergedNd, ?_, ?_, ?_, ?_⟩
                · intro p hp
                  have ⟨hIn, hNe⟩ := hTailSub p hp
                  exact (hFree.2.2.2.2.2.1 p).mpr ⟨hNe, hSub p hIn⟩
                · intro p hp; exact (hTailSub p hp).1
                · intro p hp; exact ((hFree.2.2.2.2.2.1 p).mp hp).2
                · intro p hpNot
                  have hpNeR : p ≠ pR := fun hEq =>
                    hpNot (hEq ▸ List.mem_append_right _ (by simp [IndexTree.pages]))
                  rw [hFree.2.2.2.2.2.1 p]
                  exact ⟨fun h => h.2, fun h => ⟨hpNeR, h⟩⟩
              · simp only [hFit, ↓reduceIte]
                by_cases hUnder : cL.length < minFill ∨ cR.length < minFill
                · simp only [hUnder, ↓reduceIte, IndexRebalPost]
                  have hMidLt : (cL ++ [(rL, sep)] ++ cR).length / 2 <
                      (cL ++ [(rL, sep)] ++ cR).length := by omega
                  have hSp := splitIndexInteriorCells_del_spec (pL := pL) (pR := pR) hCombInv hMidLt
                  generalize hCall : splitIndexInteriorCells pL pR (cL ++ [(rL, sep)] ++ cR) rR
                      ((cL ++ [(rL, sep)] ++ cR).length / 2) = res at hSp ⊢
                  rcases res with ⟨l', sep', r'⟩
                  rcases hSp with ⟨hSep', hL', hR', hAbs', hPages', hRootL', hRootR'⟩
                  have hLPages : l'.pages = pL :: l'.pages.tail := by
                    cases l' <;> simp [IndexTree.rootPage, IndexTree.pages] at hRootL' ⊢ <;> exact hRootL'
                  have hRPages : r'.pages = pR :: r'.pages.tail := by
                    cases r' <;> simp [IndexTree.rootPage, IndexTree.pages] at hRootR' ⊢ <;> exact hRootR'
                  have hTailsEq : l'.pages.tail ++ r'.pages.tail =
                      (IndexTree.cellsPages cL ++ rL.pages) ++ (IndexTree.cellsPages cR ++ rR.pages) := by
                    rw [hPages', hCombPages, List.append_assoc]
                  have hTailsNd : (l'.pages.tail ++ r'.pages.tail).Nodup := by
                    rw [hTailsEq]; exact nodup_append_new hNdParts.1.2 hNdParts.2.1.2 hDisjLR
                  have hNdNew : (l'.pages ++ r'.pages).Nodup := by
                    rw [hLPages, hRPages]
                    have hT := List.nodup_append.mp hTailsNd
                    have hpLNotTails : pL ∉ l'.pages.tail ++ r'.pages.tail := by
                      rw [hTailsEq, List.mem_append]
                      rintro (h1 | h2)
                      · exact hNdParts.1.1 h1
                      · exact hNdParts.2.2 pL (List.mem_cons_self ..) pL (List.mem_cons_of_mem _ h2) rfl
                    have hpRNotTails : pR ∉ l'.pages.tail ++ r'.pages.tail := by
                      rw [hTailsEq, List.mem_append]
                      rintro (h1 | h2)
                      · exact hNdParts.2.2 pR (List.mem_cons_of_mem _ h1) pR (List.mem_cons_self ..) rfl
                      · exact hNdParts.2.1.1 h2
                    have hpLNeR : pL ≠ pR := fun hEq =>
                      hNdParts.2.2 pL (List.mem_cons_self ..) pR (List.mem_cons_self ..) hEq
                    apply nodup_append_new
                    · exact List.nodup_cons.mpr ⟨fun h => hpLNotTails (List.mem_append_left _ h), hT.1⟩
                    · exact List.nodup_cons.mpr ⟨fun h => hpRNotTails (List.mem_append_right _ h), hT.2.1⟩
                    · intro q hqL hqR
                      rcases List.mem_cons.mp hqL with rfl | hqLT
                      · rcases List.mem_cons.mp hqR with hEq | hqRT
                        · exact hpLNeR hEq
                        · exact hpLNotTails (List.mem_append_right _ hqRT)
                      · rcases List.mem_cons.mp hqR with rfl | hqRT
                        · exact hpRNotTails (List.mem_append_left _ hqLT)
                        · exact hT.2.2 q hqLT q hqRT rfl
                  have hSubNew : ∀ p, p ∈ l'.pages ++ r'.pages →
                      p ∈ (IndexTree.interior pL cL rL).pages ++ (IndexTree.interior pR cR rR).pages := by
                    intro p hp
                    rw [hLPages, hRPages, List.mem_append, List.mem_cons, List.mem_cons] at hp
                    rcases hp with (rfl | hpLT) | (rfl | hpRT)
                    · exact List.mem_append_left _ (by simp [IndexTree.pages])
                    · have hMem : p ∈ l'.pages.tail ++ r'.pages.tail := List.mem_append_left _ hpLT
                      rw [hTailsEq, List.mem_append] at hMem
                      rcases hMem with h1 | h2
                      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                    · exact List.mem_append_right _ (by simp [IndexTree.pages])
                    · have hMem : p ∈ l'.pages.tail ++ r'.pages.tail := List.mem_append_right _ hpRT
                      rw [hTailsEq, List.mem_append] at hMem
                      rcases hMem with h1 | h2
                      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                  refine ⟨hSep', hL', hR', by rw [hAbs', hCombAbs], trivial, hNdNew, hSubNew⟩
                · simp only [hUnder, ↓reduceIte, IndexRebalPost, IndexTreeInv]
                  exact ⟨hSep, hL, hR, trivial, trivial, hNd, fun _ hp => hp⟩

/-! ### 3. Index Root Shrinkage Correctness (`shrinkIndexRoot_spec`) -/

theorem shrinkIndexRoot_spec {h : Nat} {t : IndexTree} {st : OwnershipState}
    (hTree : IndexTreeInv none none h t)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : t.pages.Nodup)
    (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
    let (t', st', shrunk) := shrinkIndexRoot t st
    let h' := if shrunk then h - 1 else h
    IndexTreeInv none none h' t' ∧
    AbsIndex t' = AbsIndex t ∧
    t'.rootPage = t.rootPage ∧
    (shrunk = true → t'.height + 1 = t.height) ∧
    (shrunk = false → t'.height = t.height) ∧
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    t'.pages.Nodup ∧
    (∀ p, p ∈ t'.pages → p ∈ st'.reserved) ∧
    (∀ p, p ∈ t'.pages → p ∈ t.pages) ∧
    (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
    (∀ p, p ∉ t.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved)) := by
  cases t with
  | leaf p entries =>
      simp only [shrinkIndexRoot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTree, trivial, trivial, (fun h => nomatch h), (fun _ => trivial), hOwn, hNd, hSub,
        (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial)⟩
  | interior p cells child =>
      cases cells with
      | cons hd tl =>
          simp only [shrinkIndexRoot, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hTree, trivial, trivial, (fun h => nomatch h), (fun _ => trivial), hOwn, hNd, hSub,
            (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial)⟩
      | nil =>
          cases h with
          | zero => simp [IndexTreeInv] at hTree
          | succ h' =>
              simp only [IndexTreeInv, IndexCellsInv] at hTree
              simp only [shrinkIndexRoot, ↓reduceIte, Nat.add_sub_cancel]
              have hChildPages : child.pages = child.rootPage :: child.pages.tail := by
                cases child <;> simp [IndexTree.rootPage, IndexTree.pages]
              have hChildRootRes : child.rootPage ∈ st.reserved := by
                apply hSub
                simp only [IndexTree.pages, IndexTree.cellsPages, List.singleton_append]
                rw [hChildPages]
                exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              have hFree := ownFree_spec st child.rootPage hOwn hChildRootRes
              simp only [IndexTree.pages, IndexTree.cellsPages, List.singleton_append] at hNd
              rw [hChildPages, List.nodup_cons, List.nodup_cons] at hNd
              rcases hNd with ⟨hpNotChild, hChildRootNotTail, hTailNd⟩
              have hpNeChildRoot : p ≠ child.rootPage := fun hEq =>
                hpNotChild (hEq ▸ List.mem_cons_self ..)
              have hNewNd : (reRootIndex child p).pages.Nodup := by
                rw [reRootIndex_pages, List.nodup_cons]
                exact ⟨fun hIn => hpNotChild (List.mem_cons_of_mem _ hIn), hTailNd⟩
              have hNewSub : ∀ q, q ∈ (reRootIndex child p).pages → q ∈ (ownFree st child.rootPage).reserved := by
                intro q hq
                rw [reRootIndex_pages, List.mem_cons] at hq
                rw [hFree.2.2.2.2.2.1 q]
                rcases hq with rfl | hqTail
                · exact ⟨hpNeChildRoot, hSub q (by simp [IndexTree.pages])⟩
                · refine ⟨fun hEq => hChildRootNotTail (hEq ▸ hqTail), hSub q ?_⟩
                  simp only [IndexTree.pages, IndexTree.cellsPages, List.singleton_append]
                  rw [hChildPages]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqTail)
              have hNewInOld : ∀ q, q ∈ (reRootIndex child p).pages →
                  q ∈ (IndexTree.interior p [] child).pages := by
                intro q hq
                rw [reRootIndex_pages, List.mem_cons] at hq
                simp only [IndexTree.pages, IndexTree.cellsPages, List.singleton_append]
                rw [hChildPages]
                rcases hq with rfl | hqTail
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqTail)
              refine ⟨reRootIndex_inv hTree, by simp [reRootIndex_abs, AbsIndex, AbsIndexCells],
                by cases child <;> rfl, ?_, (fun h => nomatch h), hFree.1, hNewNd, hNewSub,
                hNewInOld, (fun q hq => ((hFree.2.2.2.2.2.1 q).mp hq).2), ?_⟩
              · intro _
                have hH1 : (reRootIndex child p).height = h' :=
                  indexTreeInv_height (reRootIndex_inv hTree)
                have hH2 : child.height = h' := indexTreeInv_height hTree
                simp [IndexTree.height, hH1, hH2]
              · intro q hqNot
                have hqNe : q ≠ child.rootPage := fun hEq => by
                  apply hqNot
                  simp only [IndexTree.pages, IndexTree.cellsPages, List.singleton_append]
                  rw [hChildPages, hEq]
                  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                rw [hFree.2.2.2.2.2.1 q]
                exact ⟨fun h => h.2, fun h => ⟨hqNe, h⟩⟩

end VSqlite.Proofs.BTree
