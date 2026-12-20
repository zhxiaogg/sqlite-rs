/-
  Kernel-checked Lean 4 proofs for Table B+Tree sibling rebalancing (merge &
  redistribution) and root shrinkage (`rebalanceTablePair_spec`,
  `shrinkTableRoot_spec`) (Phase 2.6 — Module 2a of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteLeaf
import Proofs.BTree.InsertTreeHelpers

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Table Interior Cell-List Append & Split Helpers -/

private theorem absTableCells_append (xs ys : List (TableTree × RowId)) :
    AbsTableCells (xs ++ ys) = AbsTableCells xs ++ AbsTableCells ys := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, _⟩
      simp only [List.cons_append, AbsTableCells, ih, List.append_assoc]

private theorem tableCellsPages_append (xs ys : List (TableTree × RowId)) :
    TableTree.cellsPages (xs ++ ys) = TableTree.cellsPages xs ++ TableTree.cellsPages ys := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨c, _⟩
      simp only [List.cons_append, TableTree.cellsPages, ih, List.append_assoc]

private theorem tableCellsInv_last_ge {hi : Option RowId} {h : Nat}
    {ck lastK : RowId} {rest : List (TableTree × RowId)} {r : TableTree}
    (hRest : TableCellsInv (some ck) hi h rest r)
    (hLast : (rest.getLast?).map Prod.snd = some lastK) :
    compareRowid ck lastK = .lt := by
  induction rest generalizing ck with
  | nil => simp at hLast
  | cons hd tl ih =>
      rcases hd with ⟨c2, ck2⟩
      simp only [TableCellsInv] at hRest
      rcases hRest with ⟨hck2, _, htl⟩
      have hCkLt2 : compareRowid ck ck2 = .lt := by
        simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck2
        exact cmp_lt_of_gt compareRowid_lawful hck2.1
      cases tl with
      | nil =>
          simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hLast
          subst hLast
          exact hCkLt2
      | cons hd3 tl3 =>
          have hLast' : ((hd3 :: tl3).getLast?).map Prod.snd = some lastK := by
            simpa [List.getLast?_cons_cons] using hLast
          exact compareRowid_lawful.trans_lt ck ck2 lastK hCkLt2 (ih htl hLast')

private theorem tableCellsInv_append {lo hi : Option RowId} {h : Nat} {sep : RowId}
    {cL cR : List (TableTree × RowId)} {rL rR : TableTree}
    (hSep : tableKeyInBounds lo hi sep = true)
    (hStrict : tableSepStrict cL sep = true)
    (hL : TableCellsInv lo (some sep) h cL rL)
    (hR : TableCellsInv (some sep) hi h cR rR) :
    TableCellsInv lo hi h (cL ++ [(rL, sep)] ++ cR) rR := by
  induction cL generalizing lo with
  | nil =>
      simp only [List.nil_append, List.singleton_append, TableCellsInv] at hL ⊢
      exact ⟨hSep, hL, hR⟩
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [TableCellsInv] at hL
      rcases hL with ⟨hck, hc, hrest⟩
      have hckHi : tableKeyInBounds lo hi ck = true := by
        apply tableKeyInBounds_mono_hi _ hck
        cases hi with
        | none => trivial
        | some u =>
            simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hSep
            exact hSep.2
      have hCkLtSep : compareRowid ck sep = .lt := by
        cases rest with
        | nil =>
            simp only [tableSepStrict, List.getLast?_singleton, beq_iff_eq] at hStrict
            exact hStrict
        | cons hd2 tl2 =>
            unfold tableSepStrict at hStrict
            rw [List.getLast?_cons_cons] at hStrict
            cases hG : (hd2 :: tl2).getLast? with
            | none => simp [List.getLast?_eq_none_iff] at hG
            | some lastPair =>
                rw [hG] at hStrict
                simp only [beq_iff_eq] at hStrict
                have hLtLast : compareRowid ck lastPair.2 = .lt :=
                  tableCellsInv_last_ge hrest (by rw [hG]; rfl)
                exact compareRowid_lawful.trans_lt ck lastPair.2 sep hLtLast hStrict
      have hSepLo : tableKeyInBounds (some ck) hi sep = true := by
        simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep ⊢
        exact ⟨cmp_gt_of_lt compareRowid_lawful hCkLtSep, hSep.2⟩
      have hStrict' : tableSepStrict rest sep = true := by
        cases rest with
        | nil => rfl
        | cons hd2 tl2 =>
            unfold tableSepStrict at hStrict ⊢
            rwa [List.getLast?_cons_cons] at hStrict
      simp only [List.cons_append, TableCellsInv]
      exact ⟨hckHi, hc, ih hSepLo hStrict' hrest⟩

private theorem splitTableInteriorCells_del_spec {lo hi : Option RowId} {h : Nat}
    {pL pR : Nat} {cells : List (TableTree × RowId)} {right : TableTree} {mid : Nat}
    (hInv : TableCellsInv lo hi h cells right)
    (hMidLt : mid + 1 < cells.length) :
    let (lTree, sep, rTree) := splitTableInteriorCells pL pR cells right mid
    tableKeyInBounds lo hi sep = true ∧
    StrictUpperRowId hi sep ∧
    TableTreeInv lo (some sep) (h + 1) lTree ∧
    TableTreeInv (some sep) hi (h + 1) rTree ∧
    AbsTable lTree ++ AbsTable rTree = AbsTableCells cells ++ AbsTable right ∧
    lTree.pages.tail ++ rTree.pages.tail = TableTree.cellsPages cells ++ right.pages ∧
    lTree.rootPage = pL ∧ rTree.rootPage = pR := by
  induction cells generalizing lo mid with
  | nil => simp at hMidLt
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [TableCellsInv] at hInv
      rcases hInv with ⟨hck, hc, hrest⟩
      cases mid with
      | zero =>
          cases rest with
          | nil => simp at hMidLt
          | cons hd2 rest2 =>
              rcases hd2 with ⟨c2, ck2⟩
              simp only [TableCellsInv] at hrest
              rcases hrest with ⟨hck2, hc2, hrest2⟩
              simp only [splitTableInteriorCells, List.take_zero, List.drop_zero,
                TableTreeInv, TableCellsInv, AbsTable, AbsTableCells, TableTree.pages,
                TableTree.cellsPages, TableTree.rootPage, List.cons_append, List.tail_cons,
                List.nil_append, List.append_assoc]
              exact ⟨hck, tableKeyInBounds_strict_hi_of_witness hck2, hc, ⟨hck2, hc2, hrest2⟩,
                trivial, trivial, trivial, trivial⟩
      | succ m =>
          have hLt : m + 1 < rest.length := by simp at hMidLt; omega
          have hRec := ih hrest hLt
          simp only [splitTableInteriorCells, List.take_succ_cons, List.drop_succ_cons] at hRec ⊢
          cases hDrop : rest.drop m with
          | nil =>
              have hLen : (rest.drop m).length = 0 := by rw [hDrop]; rfl
              rw [List.length_drop] at hLen; omega
          | cons midPair rightCells =>
              rcases midPair with ⟨midChild, sep⟩
              rw [hDrop] at hRec
              dsimp only at hRec ⊢
              rcases hRec with ⟨hSep, hSepStrict, hL, hR, hAbs, hPages, _, _⟩
              have hSepLo : tableKeyInBounds lo hi sep = true := by
                apply tableKeyInBounds_mono_lo _ hSep
                cases lo with
                | none => trivial
                | some l =>
                    simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                    dsimp only; rw [hck.1]; decide
              have hckSep : tableKeyInBounds lo (some sep) ck = true := by
                simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hck hSep ⊢
                refine ⟨hck.1, ?_⟩
                have hlt := cmp_lt_of_gt compareRowid_lawful hSep.1
                rw [hlt]; decide
              simp only [TableTreeInv, TableCellsInv] at hL hR ⊢
              refine ⟨hSepLo, hSepStrict, ⟨hckSep, hc, hL⟩, hR, ?_, ?_, rfl, rfl⟩
              · simp only [AbsTable, AbsTableCells, List.append_assoc] at hAbs ⊢
                rw [hAbs]
              · simp only [TableTree.pages, TableTree.cellsPages, List.cons_append,
                  List.tail_cons, List.append_assoc] at hPages ⊢
                rw [hPages]

/-! ### 2. `rebalanceTablePair_spec` (`rebalance_preserves_map` + Invariants) -/

/-- Post-condition for `rebalanceTablePair`. -/
def TableRebalPost (lo hi : Option RowId) (h : Nat) (l r : TableTree) (sep : RowId)
    (st : OwnershipState) : TableRebalRes → Prop
  | .merged m st' =>
      TableTreeInv lo hi h m ∧
      AbsTable m = AbsTable l ++ AbsTable r ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      m.pages.Nodup ∧
      (∀ p, p ∈ m.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ m.pages → p ∈ l.pages ++ r.pages) ∧
      (∀ p, p ∈ st'.reserved → p ∈ st.reserved) ∧
      (∀ p, p ∉ l.pages ++ r.pages → (p ∈ st'.reserved ↔ p ∈ st.reserved))
  | .pair l' sep' r' st' =>
      tableKeyInBounds lo hi sep' = true ∧
      (StrictUpperRowId hi sep' ∨ sep' = sep) ∧
      TableTreeInv lo (some sep') h l' ∧
      TableTreeInv (some sep') hi h r' ∧
      AbsTable l' ++ AbsTable r' = AbsTable l ++ AbsTable r ∧
      st' = st ∧
      (l'.pages ++ r'.pages).Nodup ∧
      (∀ p, p ∈ l'.pages ++ r'.pages → p ∈ l.pages ++ r.pages)

theorem rebalanceTablePair_spec {cap minFill h : Nat} {lo hi : Option RowId}
    {l r : TableTree} {sep : RowId} {st : OwnershipState}
    (hCap : 2 ≤ cap)
    (hSep : tableKeyInBounds lo hi sep = true)
    (hL : TableTreeInv lo (some sep) h l)
    (hR : TableTreeInv (some sep) hi h r)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : (l.pages ++ r.pages).Nodup)
    (hSub : ∀ p, p ∈ l.pages ++ r.pages → p ∈ st.reserved) :
    TableRebalPost lo hi h l r sep st (rebalanceTablePair cap minFill l sep r st) := by
  cases l with
  | leaf pL eL =>
      cases r with
      | interior _ _ _ =>
          cases h <;> simp [TableTreeInv] at hL hR
      | leaf pR eR =>
          cases h with
          | succ _ => simp [TableTreeInv] at hL
          | zero =>
              simp only [TableTreeInv] at hL hR
              have hCombValid : tableLeafEntriesValid lo hi (eL ++ eR) = true :=
                tableLeafEntriesValid_append hSep hL hR
              simp only [rebalanceTablePair]
              by_cases hFit : (eL ++ eR).length ≤ cap
              · simp only [hFit, ↓reduceIte, TableRebalPost, TableTreeInv]
                have hpRRes : pR ∈ st.reserved :=
                  hSub pR (List.mem_append_right _ (by simp [TableTree.pages]))
                have hFree := ownFree_spec st pR hOwn hpRRes
                have hpLNeR : pL ≠ pR := by
                  simp only [TableTree.pages, List.singleton_append, List.nodup_cons,
                    List.mem_singleton] at hNd
                  exact hNd.1
                have hpLRes : pL ∈ st.reserved :=
                  hSub pL (List.mem_append_left _ (by simp [TableTree.pages]))
                refine ⟨hCombValid, rfl, hFree.1, by simp [TableTree.pages], ?_, ?_, ?_, ?_⟩
                · intro p hp
                  simp only [TableTree.pages, List.mem_singleton] at hp
                  rw [hp]
                  exact (hFree.2.2.2.2.2.1 pL).mpr ⟨hpLNeR, hpLRes⟩
                · intro p hp
                  simp only [TableTree.pages, List.mem_singleton] at hp
                  rw [hp]
                  exact List.mem_append_left _ (by simp [TableTree.pages])
                · intro p hp
                  exact ((hFree.2.2.2.2.2.1 p).mp hp).2
                · intro p hpNot
                  have hpNeR : p ≠ pR := fun hEq =>
                    hpNot (hEq ▸ List.mem_append_right _ (by simp [TableTree.pages]))
                  rw [hFree.2.2.2.2.2.1 p]
                  exact ⟨fun h => h.2, fun h => ⟨hpNeR, h⟩⟩
              · simp only [hFit, ↓reduceIte]
                by_cases hUnder : eL.length < minFill ∨ eR.length < minFill
                · simp only [hUnder, ↓reduceIte, TableRebalPost, TableTreeInv, AbsTable]
                  have hMidPos : 0 < (eL ++ eR).length / 2 := by omega
                  have hMidLt : (eL ++ eR).length / 2 < (eL ++ eR).length := by omega
                  have hSp := tableLeafEntriesValid_split hCombValid hMidPos hMidLt
                  rcases hSp with ⟨hSep', hL', hR', hApp⟩
                  have hStrict' : StrictUpperRowId hi
                      ((List.take ((eL ++ eR).length / 2) (eL ++ eR)).getLastD (0, [])).1 := by
                    cases hDrop : List.drop ((eL ++ eR).length / 2) (eL ++ eR) with
                    | nil =>
                        have hLen : (List.drop ((eL ++ eR).length / 2) (eL ++ eR)).length = 0 := by rw [hDrop]; rfl
                        rw [List.length_drop] at hLen; omega
                    | cons rhd rtl =>
                        rw [hDrop] at hR'
                        simp only [tableLeafEntriesValid, Bool.and_eq_true] at hR'
                        exact tableKeyInBounds_strict_hi_of_witness hR'.1
                  exact ⟨hSep', Or.inl hStrict', hL', hR', hApp, trivial, hNd, fun _ hp => hp⟩
                · simp only [hUnder, ↓reduceIte, TableRebalPost, TableTreeInv]
                  exact ⟨hSep, Or.inr trivial, hL, hR, trivial, trivial, hNd, fun _ hp => hp⟩
  | interior pL cL rL =>
      cases r with
      | leaf _ _ =>
          cases h <;> simp [TableTreeInv] at hL hR
      | interior pR cR rR =>
          cases h with
          | zero => simp [TableTreeInv] at hL
          | succ h' =>
              simp only [TableTreeInv] at hL hR
              simp only [rebalanceTablePair]
              by_cases hStr : tableSepStrict cL sep = true
              · simp only [hStr, ↓reduceIte]
                have hCombInv : TableCellsInv lo hi h' (cL ++ [(rL, sep)] ++ cR) rR :=
                  tableCellsInv_append hSep hStr hL hR
                have hCombAbs : AbsTableCells (cL ++ [(rL, sep)] ++ cR) ++ AbsTable rR =
                    AbsTable (.interior pL cL rL) ++ AbsTable (.interior pR cR rR) := by
                  simp only [AbsTable, absTableCells_append, AbsTableCells, List.append_nil,
                    List.append_assoc]
                have hCombPages : TableTree.cellsPages (cL ++ [(rL, sep)] ++ cR) ++ rR.pages =
                    TableTree.cellsPages cL ++ rL.pages ++ TableTree.cellsPages cR ++ rR.pages := by
                  simp only [tableCellsPages_append, TableTree.cellsPages, List.append_nil,
                    List.append_assoc]
                have hNdParts := List.nodup_append.mp hNd
                simp only [TableTree.pages, List.cons_append, List.nodup_cons] at hNdParts
                have hDisjLR : ∀ q, q ∈ TableTree.cellsPages cL ++ rL.pages →
                    q ∉ TableTree.cellsPages cR ++ rR.pages := fun q hqL hqR =>
                  hNdParts.2.2 q (List.mem_cons_of_mem _ hqL) q (List.mem_cons_of_mem _ hqR) rfl
                by_cases hFit : (cL ++ [(rL, sep)] ++ cR).length ≤ cap
                · simp only [hFit, ↓reduceIte, TableRebalPost, TableTreeInv]
                  have hpRRes : pR ∈ st.reserved :=
                    hSub pR (List.mem_append_right _ (by simp [TableTree.pages]))
                  have hFree := ownFree_spec st pR hOwn hpRRes
                  have hTailSub : ∀ p, p ∈ (TableTree.interior pL (cL ++ [(rL, sep)] ++ cR) rR).pages →
                      p ∈ (TableTree.interior pL cL rL).pages ++ (TableTree.interior pR cR rR).pages ∧ p ≠ pR := by
                    intro p hp
                    simp only [TableTree.pages, List.cons_append, hCombPages, List.mem_cons,
                      List.mem_append] at hp
                    rcases hp with hEqL | ((hp1 | hp2) | hp3) | hp4
                    · rw [hEqL]
                      refine ⟨List.mem_append_left _ (by simp [TableTree.pages]), ?_⟩
                      exact fun hEq => hNdParts.2.2 pL (List.mem_cons_self ..) pR (List.mem_cons_self ..) hEq
                    · refine ⟨List.mem_append_left _ (by simp [TableTree.pages, hp1]), ?_⟩
                      exact fun hEq => hNdParts.2.2 p (List.mem_cons_of_mem _ (List.mem_append_left _ hp1)) pR (List.mem_cons_self ..) hEq
                    · refine ⟨List.mem_append_left _ (by simp [TableTree.pages, hp2]), ?_⟩
                      exact fun hEq => hNdParts.2.2 p (List.mem_cons_of_mem _ (List.mem_append_right _ hp2)) pR (List.mem_cons_self ..) hEq
                    · refine ⟨List.mem_append_right _ (by simp [TableTree.pages, hp3]), ?_⟩
                      intro hEq; rw [hEq] at hp3; exact hNdParts.2.1.1 (List.mem_append_left _ hp3)
                    · refine ⟨List.mem_append_right _ (by simp [TableTree.pages, hp4]), ?_⟩
                      intro hEq; rw [hEq] at hp4; exact hNdParts.2.1.1 (List.mem_append_right _ hp4)
                  have hMergedNd : (TableTree.interior pL (cL ++ [(rL, sep)] ++ cR) rR).pages.Nodup := by
                    simp only [TableTree.pages, List.cons_append, hCombPages, List.nodup_cons]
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
                      hpNot (hEq ▸ List.mem_append_right _ (by simp [TableTree.pages]))
                    rw [hFree.2.2.2.2.2.1 p]
                    exact ⟨fun h => h.2, fun h => ⟨hpNeR, h⟩⟩
                · simp only [hFit, ↓reduceIte]
                  by_cases hUnder : cL.length < minFill ∨ cR.length < minFill
                  · simp only [hUnder, ↓reduceIte, TableRebalPost]
                    have hMidLt : (cL ++ [(rL, sep)] ++ cR).length / 2 + 1 <
                        (cL ++ [(rL, sep)] ++ cR).length := by omega
                    have hSp := splitTableInteriorCells_del_spec (pL := pL) (pR := pR) hCombInv hMidLt
                    generalize hCall : splitTableInteriorCells pL pR (cL ++ [(rL, sep)] ++ cR) rR
                        ((cL ++ [(rL, sep)] ++ cR).length / 2) = res at hSp ⊢
                    rcases res with ⟨l', sep', r'⟩
                    rcases hSp with ⟨hSep', hStrict', hL', hR', hAbs', hPages', hRootL', hRootR'⟩
                    have hLPages : l'.pages = pL :: l'.pages.tail := by
                      cases l' <;> simp [TableTree.rootPage, TableTree.pages] at hRootL' ⊢ <;> exact hRootL'
                    have hRPages : r'.pages = pR :: r'.pages.tail := by
                      cases r' <;> simp [TableTree.rootPage, TableTree.pages] at hRootR' ⊢ <;> exact hRootR'
                    have hTailsEq : l'.pages.tail ++ r'.pages.tail =
                        (TableTree.cellsPages cL ++ rL.pages) ++ (TableTree.cellsPages cR ++ rR.pages) := by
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
                        p ∈ (TableTree.interior pL cL rL).pages ++ (TableTree.interior pR cR rR).pages := by
                      intro p hp
                      rw [hLPages, hRPages, List.mem_append, List.mem_cons, List.mem_cons] at hp
                      rcases hp with (rfl | hpLT) | (rfl | hpRT)
                      · exact List.mem_append_left _ (by simp [TableTree.pages])
                      · have hMem : p ∈ l'.pages.tail ++ r'.pages.tail := List.mem_append_left _ hpLT
                        rw [hTailsEq, List.mem_append] at hMem
                        rcases hMem with h1 | h2
                        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                      · exact List.mem_append_right _ (by simp [TableTree.pages])
                      · have hMem : p ∈ l'.pages.tail ++ r'.pages.tail := List.mem_append_right _ hpRT
                        rw [hTailsEq, List.mem_append] at hMem
                        rcases hMem with h1 | h2
                        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                    refine ⟨hSep', Or.inl hStrict', hL', hR', by rw [hAbs', hCombAbs], trivial, hNdNew, hSubNew⟩
                  · simp only [hUnder, ↓reduceIte, TableRebalPost, TableTreeInv]
                    exact ⟨hSep, Or.inr trivial, hL, hR, trivial, trivial, hNd, fun _ hp => hp⟩
              · simp only [hStr, Bool.false_eq_true, ↓reduceIte, TableRebalPost, TableTreeInv]
                exact ⟨hSep, Or.inr trivial, hL, hR, trivial, trivial, hNd, fun _ hp => hp⟩

/-! ### 3. Table Root Shrinkage Correctness (`shrinkTableRoot_spec`) -/

theorem shrinkTableRoot_spec {h : Nat} {t : TableTree} {st : OwnershipState}
    (hTree : TableTreeInv none none h t)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : t.pages.Nodup)
    (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
    let (t', st', shrunk) := shrinkTableRoot t st
    let h' := if shrunk then h - 1 else h
    TableTreeInv none none h' t' ∧
    AbsTable t' = AbsTable t ∧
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
      simp only [shrinkTableRoot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTree, trivial, trivial, (fun h => nomatch h), (fun _ => trivial), hOwn, hNd, hSub,
        (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial)⟩
  | interior p cells child =>
      cases cells with
      | cons hd tl =>
          simp only [shrinkTableRoot, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hTree, trivial, trivial, (fun h => nomatch h), (fun _ => trivial), hOwn, hNd, hSub,
            (fun _ hp => hp), (fun _ hp => hp), (fun _ _ => trivial)⟩
      | nil =>
          cases h with
          | zero => simp [TableTreeInv] at hTree
          | succ h' =>
              simp only [TableTreeInv, TableCellsInv] at hTree
              simp only [shrinkTableRoot, ↓reduceIte, Nat.add_sub_cancel]
              have hChildPages : child.pages = child.rootPage :: child.pages.tail := by
                cases child <;> simp [TableTree.rootPage, TableTree.pages]
              have hChildRootRes : child.rootPage ∈ st.reserved := by
                apply hSub
                simp only [TableTree.pages, TableTree.cellsPages, List.singleton_append]
                rw [hChildPages]
                exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              have hFree := ownFree_spec st child.rootPage hOwn hChildRootRes
              simp only [TableTree.pages, TableTree.cellsPages, List.singleton_append] at hNd
              rw [hChildPages, List.nodup_cons, List.nodup_cons] at hNd
              rcases hNd with ⟨hpNotChild, hChildRootNotTail, hTailNd⟩
              have hpNeChildRoot : p ≠ child.rootPage := fun hEq =>
                hpNotChild (hEq ▸ List.mem_cons_self ..)
              have hNewNd : (reRootTable child p).pages.Nodup := by
                rw [reRootTable_pages, List.nodup_cons]
                exact ⟨fun hIn => hpNotChild (List.mem_cons_of_mem _ hIn), hTailNd⟩
              have hNewSub : ∀ q, q ∈ (reRootTable child p).pages → q ∈ (ownFree st child.rootPage).reserved := by
                intro q hq
                rw [reRootTable_pages, List.mem_cons] at hq
                rw [hFree.2.2.2.2.2.1 q]
                rcases hq with rfl | hqTail
                · exact ⟨hpNeChildRoot, hSub q (by simp [TableTree.pages])⟩
                · refine ⟨fun hEq => hChildRootNotTail (hEq ▸ hqTail), hSub q ?_⟩
                  simp only [TableTree.pages, TableTree.cellsPages, List.singleton_append]
                  rw [hChildPages]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqTail)
              have hNewInOld : ∀ q, q ∈ (reRootTable child p).pages →
                  q ∈ (TableTree.interior p [] child).pages := by
                intro q hq
                rw [reRootTable_pages, List.mem_cons] at hq
                simp only [TableTree.pages, TableTree.cellsPages, List.singleton_append]
                rw [hChildPages]
                rcases hq with rfl | hqTail
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqTail)
              refine ⟨reRootTable_inv hTree, by simp [reRootTable_abs, AbsTable, AbsTableCells],
                by cases child <;> rfl, ?_, (fun h => nomatch h), hFree.1, hNewNd, hNewSub,
                hNewInOld, (fun q hq => ((hFree.2.2.2.2.2.1 q).mp hq).2), ?_⟩
              · intro _
                have hH1 : (reRootTable child p).height = h' :=
                  tableTreeInv_height (reRootTable_inv hTree)
                have hH2 : child.height = h' := tableTreeInv_height hTree
                simp [TableTree.height, hH1, hH2]
              · intro q hqNot
                have hqNe : q ≠ child.rootPage := fun hEq => by
                  apply hqNot
                  simp only [TableTree.pages, TableTree.cellsPages, List.singleton_append]
                  rw [hChildPages, hEq]
                  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                rw [hFree.2.2.2.2.2.1 q]
                exact ⟨fun h => h.2, fun h => ⟨hqNe, h⟩⟩

end VSqlite.Proofs.BTree
