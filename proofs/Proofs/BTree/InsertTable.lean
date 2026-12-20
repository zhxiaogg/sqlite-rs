/-
  Kernel-checked Lean 4 proofs for Table B+Tree (`0x05`/`0x0D`) interior insertion,
  cascading splits, `AbsTable` refinement, `OwnershipInv`, and `AcyclicTable`
  (Phase 2.5 — Module 3 of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Insert
import Proofs.BTree.InsertTreeHelpers

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Interior Table Split Lemma -/

private theorem splitTableInteriorCells_spec {lo hi : Option RowId} {h : Nat}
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

/-! ### 2. Post-Conditions & Leaf Insertion Spec -/

/-- Post-condition for `insertTableGo`. -/
def TableGoPost (lo hi : Option RowId) (h : Nat) (t : TableTree) (st : OwnershipState)
    (k : RowId) (v : Payload) : TableInsertRes → Prop
  | .same t' st' =>
      TableTreeInv lo hi h t' ∧
      AbsTable t' = OrderedMap.insert compareRowid k v (AbsTable t) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      t'.pages.Nodup ∧
      (∀ p, p ∈ t'.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ t'.pages → p ∈ t.pages ∨ p ∉ st.reserved) ∧
      t'.rootPage = t.rootPage
  | .split l sep r st' =>
      tableKeyInBounds lo hi sep = true ∧
      StrictUpperRowId hi sep ∧
      TableTreeInv lo (some sep) h l ∧
      TableTreeInv (some sep) hi h r ∧
      AbsTable l ++ AbsTable r = OrderedMap.insert compareRowid k v (AbsTable t) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      (l.pages ++ r.pages).Nodup ∧
      (∀ p, p ∈ l.pages ++ r.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ l.pages ++ r.pages → p ∈ t.pages ∨ p ∉ st.reserved) ∧
      l.rootPage = t.rootPage

/-- Post-condition for `insertTableCells`. -/
def TableCellsPost (lo hi : Option RowId) (h : Nat)
    (cells : List (TableTree × RowId)) (r : TableTree) (st : OwnershipState)
    (k : RowId) (v : Payload) :
    List (TableTree × RowId) × TableTree × OwnershipState → Prop
  | (cells', r', st') =>
      TableCellsInv lo hi h cells' r' ∧
      AbsTableCells cells' ++ AbsTable r' =
        OrderedMap.insert compareRowid k v (AbsTableCells cells ++ AbsTable r) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      (TableTree.cellsPages cells' ++ r'.pages).Nodup ∧
      (∀ p, p ∈ TableTree.cellsPages cells' ++ r'.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ TableTree.cellsPages cells' ++ r'.pages →
        p ∈ TableTree.cellsPages cells ++ r.pages ∨ p ∉ st.reserved)

private theorem insertTableLeaf_spec {cap p : Nat} {lo hi : Option RowId}
    {entries : List (RowId × Payload)} {st : OwnershipState} {k : RowId} {v : Payload}
    (hCap : 2 ≤ cap)
    (hv : tableLeafEntriesValid lo hi entries = true)
    (hk : tableKeyInBounds lo hi k = true)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hpRes : p ∈ st.reserved) :
    TableGoPost lo hi 0 (.leaf p entries) st k v (insertTableLeaf cap p entries st k v) := by
  unfold insertTableLeaf
  have hIns := tableLeafEntriesValid_insert hv hk v
  by_cases hLen : (OrderedMap.insert compareRowid k v entries).length ≤ cap
  · simp only [hLen, ↓reduceIte, TableGoPost, TableTreeInv, AbsTable, TableTree.pages,
      TableTree.rootPage]
    refine ⟨hIns, trivial, hOwn, by simp, ?_, fun _ h => h, ?_, trivial⟩
    · intro q hq; rw [List.mem_singleton.mp hq]; exact hpRes
    · intro q hq; exact Or.inl hq
  · simp only [hLen, ↓reduceIte]
    have hGt : cap < (OrderedMap.insert compareRowid k v entries).length := Nat.lt_of_not_le hLen
    have hMidPos : 0 < (OrderedMap.insert compareRowid k v entries).length / 2 := by omega
    have hMidLt : (OrderedMap.insert compareRowid k v entries).length / 2 <
        (OrderedMap.insert compareRowid k v entries).length := by omega
    have hSp := tableLeafEntriesValid_split hIns hMidPos hMidLt
    have hAl := allocPageOwn_preserves_inv st hOwn
    rcases hSp with ⟨hSep, hL, hR, hApp⟩
    rcases hAl with ⟨hOwn', hpRNot, hpRIn, hMono⟩
    have hSepStrict : StrictUpperRowId hi
        (splitTableLeafEntries (OrderedMap.insert compareRowid k v entries)
          ((OrderedMap.insert compareRowid k v entries).length / 2)).2.1 := by
      have hDropNe : (OrderedMap.insert compareRowid k v entries).drop
          ((OrderedMap.insert compareRowid k v entries).length / 2) ≠ [] := by
        intro hEmpty
        have hLen0 : ((OrderedMap.insert compareRowid k v entries).drop
            ((OrderedMap.insert compareRowid k v entries).length / 2)).length = 0 := by
          rw [hEmpty]; rfl
        rw [List.length_drop] at hLen0; omega
      cases hDr : (OrderedMap.insert compareRowid k v entries).drop
          ((OrderedMap.insert compareRowid k v entries).length / 2) with
      | nil => exact absurd hDr hDropNe
      | cons hd tl =>
          have hR' : tableLeafEntriesValid
              (some (splitTableLeafEntries (OrderedMap.insert compareRowid k v entries)
                ((OrderedMap.insert compareRowid k v entries).length / 2)).2.1)
              hi (hd :: tl) = true := by
            simpa only [splitTableLeafEntries, hDr] using hR
          simp only [tableLeafEntriesValid, Bool.and_eq_true] at hR'
          exact tableKeyInBounds_strict_hi_of_witness hR'.1
    simp only [TableGoPost, TableTreeInv, AbsTable, TableTree.pages, TableTree.rootPage,
      List.cons_append, List.nil_append]
    refine ⟨hSep, hSepStrict, hL, hR, hApp, hOwn', ?_, ?_, hMono, ?_, trivial⟩
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hpRNot (List.mem_singleton.mp hmem ▸ hpRes), by simp⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hMono _ hpRes
      · rw [List.mem_singleton.mp hq']; exact hpRIn
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl (List.mem_singleton.mpr rfl)
      · rw [List.mem_singleton.mp hq']; exact Or.inr hpRNot

/-! ### 3. Main Structural Induction (`insertTableGo_spec` & `insertTableCells_spec`) -/

mutual
  theorem insertTableGo_spec {cap : Nat} (hCap : 2 ≤ cap)
      {h : Nat} {lo hi : Option RowId} (t : TableTree) {st : OwnershipState}
      {k : RowId} {v : Payload}
      (hv : TableTreeInv lo hi h t)
      (hk : tableKeyInBounds lo hi k = true)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : t.pages.Nodup)
      (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
      TableGoPost lo hi h t st k v (insertTableGo cap t st k v) := by
    match h, t with
    | 0, .leaf p entries =>
        simp only [TableTreeInv] at hv
        rw [insertTableGo]
        exact insertTableLeaf_spec hCap hv hk hOwn (hSub p (by simp [TableTree.pages]))
    | _ + 1, .leaf _ _ => simp only [TableTreeInv] at hv
    | 0, .interior _ _ _ => simp only [TableTreeInv] at hv
    | h + 1, .interior p cells r =>
        simp only [TableTreeInv] at hv
        rw [insertTableGo]
        simp only [TableTree.pages, List.cons_append, List.nodup_cons] at hNd
        rcases hNd with ⟨hpNotChild, hChildNd⟩
        have hpRes : p ∈ st.reserved := hSub p (by simp [TableTree.pages])
        have hChildSub : ∀ q, q ∈ TableTree.cellsPages cells ++ r.pages → q ∈ st.reserved :=
          fun q hq => hSub q (by simp [TableTree.pages, hq])
        have hRes := insertTableCells_spec hCap cells r (v := v) hv hk hOwn hChildNd hChildSub
        generalize hCall : insertTableCells cap cells r st k v = res at hRes ⊢
        rcases res with ⟨cells', r', st'⟩
        rcases hRes with ⟨hCInv, hCAbs, hOwn', hCNd, hCSub, hMono, hCNew⟩
        have hpNotChild' : p ∉ TableTree.cellsPages cells' ++ r'.pages := by
          intro hpIn
          rcases hCNew p hpIn with hpOld | hpNotOld
          · exact hpNotChild hpOld
          · exact hpNotOld hpRes
        by_cases hLen : cells'.length ≤ cap
        · simp only [hLen, ↓reduceIte, TableGoPost, TableTreeInv, AbsTable, TableTree.pages,
            TableTree.rootPage, List.cons_append]
          refine ⟨hCInv, hCAbs, hOwn', List.nodup_cons.mpr ⟨hpNotChild', hCNd⟩, ?_, hMono, ?_, trivial⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hMono _ hpRes
            · exact hCSub q hq'
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inl (List.mem_cons_self ..)
            · rcases hCNew q hq' with hOld | hNew
              · exact Or.inl (List.mem_cons_of_mem _ hOld)
              · exact Or.inr hNew
        · simp only [hLen, ↓reduceIte]
          have hMidLt : cells'.length / 2 + 1 < cells'.length := by omega
          have hAl := allocPageOwn_preserves_inv st' hOwn'
          rcases hAl with ⟨hOwn'', hpRNot', hpRIn'', hMono'⟩
          have hSp := splitTableInteriorCells_spec (pL := p) (pR := (allocPageOwn st').2) hCInv hMidLt
          generalize hSplit : splitTableInteriorCells p (allocPageOwn st').2 cells' r' (cells'.length / 2) = sp at hSp ⊢
          rcases sp with ⟨lTree, sep, rTree⟩
          rcases hSp with ⟨hSep, hSepStrict, hL, hR, hAbs, hPagesTail, hLRoot, hRRoot⟩
          have hLPages : lTree.pages = p :: lTree.pages.tail := by
            cases lTree <;> simp [TableTree.rootPage, TableTree.pages] at hLRoot ⊢ <;> exact hLRoot
          have hRPages : rTree.pages = (allocPageOwn st').2 :: rTree.pages.tail := by
            cases rTree <;> simp [TableTree.rootPage, TableTree.pages] at hRRoot ⊢ <;> exact hRRoot
          have hTailNd : (lTree.pages.tail ++ rTree.pages.tail).Nodup := hPagesTail ▸ hCNd
          have hTailNdParts := List.nodup_append.mp hTailNd
          have hpRNotTail : (allocPageOwn st').2 ∉ lTree.pages.tail ++ rTree.pages.tail := by
            intro hIn; rw [hPagesTail] at hIn; exact hpRNot' (hCSub _ hIn)
          have hpNotTail : p ∉ lTree.pages.tail ++ rTree.pages.tail := by
            intro hIn; rw [hPagesTail] at hIn; exact hpNotChild' hIn
          have hpNeR : p ≠ (allocPageOwn st').2 := fun hEq => hpRNot' (hEq ▸ hMono p hpRes)
          have hAppNd : (lTree.pages ++ rTree.pages).Nodup := by
            rw [hLPages, hRPages, List.cons_append, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hIn
              rcases List.mem_append.mp hIn with h1 | h2
              · exact hpNotTail (List.mem_append_left _ h1)
              · rcases List.mem_cons.mp h2 with hEq | h2'
                · exact hpNeR hEq
                · exact hpNotTail (List.mem_append_right _ h2')
            · apply nodup_append_new hTailNdParts.1
                (List.nodup_cons.mpr ⟨fun h => hpRNotTail (List.mem_append_right _ h), hTailNdParts.2.1⟩)
              intro q hqL hqR
              rcases List.mem_cons.mp hqR with rfl | hqR'
              · exact hpRNotTail (List.mem_append_left _ hqL)
              · exact hTailNdParts.2.2 q hqL q hqR' rfl
          simp only [TableGoPost]
          refine ⟨hSep, hSepStrict, hL, hR, hAbs.trans hCAbs, hOwn'', hAppNd, ?_,
            fun q hq => hMono' q (hMono q hq), ?_, hLRoot⟩
          · intro q hq
            rw [hLPages, hRPages] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hMono' _ (hMono _ hpRes)
              · exact hMono' q (hCSub q (hPagesTail ▸ List.mem_append_left _ h1'))
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact hpRIn''
              · exact hMono' q (hCSub q (hPagesTail ▸ List.mem_append_right _ h2'))
          · intro q hq
            rw [hLPages, hRPages] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact Or.inl (by simp [TableTree.pages])
              · rcases hCNew q (hPagesTail ▸ List.mem_append_left _ h1') with hOld | hNew
                · exact Or.inl (by simp [TableTree.pages, hOld])
                · exact Or.inr hNew
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact Or.inr (fun hIn => hpRNot' (hMono _ hIn))
              · rcases hCNew q (hPagesTail ▸ List.mem_append_right _ h2') with hOld | hNew
                · exact Or.inl (by simp [TableTree.pages, hOld])
                · exact Or.inr hNew
  termination_by sizeOf t

  theorem insertTableCells_spec {cap : Nat} (hCap : 2 ≤ cap)
      {h : Nat} {lo hi : Option RowId} (cells : List (TableTree × RowId)) (r : TableTree)
      {st : OwnershipState} {k : RowId} {v : Payload}
      (hv : TableCellsInv lo hi h cells r)
      (hk : tableKeyInBounds lo hi k = true)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : (TableTree.cellsPages cells ++ r.pages).Nodup)
      (hSub : ∀ p, p ∈ TableTree.cellsPages cells ++ r.pages → p ∈ st.reserved) :
      TableCellsPost lo hi h cells r st k v (insertTableCells cap cells r st k v) := by
    match cells with
    | [] =>
        simp only [TableCellsInv] at hv
        rw [insertTableCells]
        simp only [TableTree.cellsPages, List.nil_append] at hNd hSub
        have hGo := insertTableGo_spec hCap r (v := v) hv hk hOwn hNd hSub
        generalize hCall : insertTableGo cap r st k v = res at hGo ⊢
        cases res with
        | same r' st' =>
            rcases hGo with ⟨hInv, hAbs, hOwn', hNd', hSub', hMono, hNew, _⟩
            simp only [TableCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
              List.nil_append]
            exact ⟨hInv, hAbs, hOwn', hNd', hSub', hMono, hNew⟩
        | split l sep r' st' =>
            rcases hGo with ⟨hSep, _, hL, hR, hAbs, hOwn', hNd', hSub', hMono, hNew, _⟩
            simp only [TableCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
              List.nil_append, List.append_nil]
            exact ⟨⟨hSep, hL, hR⟩, hAbs, hOwn', hNd', hSub', hMono, hNew⟩
    | (c, ck) :: rest =>
        simp only [TableCellsInv] at hv
        rcases hv with ⟨hck, hc, hrest⟩
        rw [insertTableCells]
        simp only [TableTree.cellsPages, List.append_assoc] at hNd hSub
        have hNdParts := List.nodup_append.mp hNd
        by_cases hLe : (compareRowid k ck != .gt) = true
        · simp only [hLe, ↓reduceIte]
          have hkC : tableKeyInBounds lo (some ck) k = true := by
            simp only [tableKeyInBounds, Bool.and_eq_true] at hk ⊢
            exact ⟨hk.1, hLe⟩
          have hSubC : ∀ p, p ∈ c.pages → p ∈ st.reserved :=
            fun p hp => hSub p (List.mem_append_left _ hp)
          have hSubR : ∀ p, p ∈ TableTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
            fun p hp => hSub p (List.mem_append_right _ hp)
          have hRightLt : ∀ e ∈ AbsTableCells rest ++ AbsTable r, compareRowid k e.1 = .lt := by
            intro e he
            have hInt : TableTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
              simp only [TableTreeInv]; exact hrest
            have heIn := tableTreeInv_all_inBounds hInt e he
            simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at heIn
            have hcke : compareRowid ck e.1 = .lt := cmp_lt_of_gt compareRowid_lawful heIn.1
            simp only [bne_iff_ne, ne_eq] at hLe
            cases hkck : compareRowid k ck with
            | gt => exact absurd hkck hLe
            | eq => exact compareRowid_lawful.lt_of_eq_of_lt k ck e.1 hkck hcke
            | lt => exact compareRowid_lawful.trans_lt k ck e.1 hkck hcke
          have hGo := insertTableGo_spec hCap c (v := v) hc hkC hOwn hNdParts.1 hSubC
          generalize hCall : insertTableGo cap c st k v = res at hGo ⊢
          cases res with
          | same c' st' =>
              rcases hGo with ⟨hInv', hAbs', hOwn', hNd', hSub', hMono, hNew, _⟩
              simp only [TableCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_assoc]
              refine ⟨⟨hck, hInv', hrest⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
              · rw [hAbs', ← orderedMap_insert_append_left _ _ k v hRightLt]
              · apply nodup_append_new hNd' hNdParts.2.1
                intro p hp hInR
                rcases hNew p hp with hOld | hFresh
                · exact hNdParts.2.2 p hOld p hInR rfl
                · exact hFresh (hSubR p hInR)
              · intro p hp
                rcases List.mem_append.mp hp with h1 | h2
                · exact hSub' p h1
                · exact hMono p (hSubR p h2)
              · intro p hp
                rcases List.mem_append.mp hp with h1 | h2
                · rcases hNew p h1 with hOld | hFresh
                  · exact Or.inl (List.mem_append_left _ hOld)
                  · exact Or.inr hFresh
                · exact Or.inl (List.mem_append_right _ h2)
          | split l sep r' st' =>
              rcases hGo with ⟨hSepC, hSepStrict, hL, hR, hAbs', hOwn', hNd', hSub', hMono, hNew, _⟩
              have hSepLo : tableKeyInBounds lo hi sep = true := by
                apply tableKeyInBounds_mono_hi _ hSepC
                cases hi with
                | none => trivial
                | some u =>
                    simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
                    exact hck.2
              have hckSep : tableKeyInBounds (some sep) hi ck = true := by
                simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck ⊢
                exact ⟨cmp_gt_of_lt compareRowid_lawful hSepStrict, hck.2⟩
              simp only [TableCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
                List.append_assoc]
              refine ⟨⟨hSepLo, hL, hckSep, hR, hrest⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
              · rw [← List.append_assoc, hAbs', ← orderedMap_insert_append_left _ _ k v hRightLt]
              · rw [← List.append_assoc]
                apply nodup_append_new hNd' hNdParts.2.1
                intro p hp hInR
                rcases hNew p hp with hOld | hFresh
                · exact hNdParts.2.2 p hOld p hInR rfl
                · exact hFresh (hSubR p hInR)
              · intro p hp
                rw [← List.append_assoc] at hp
                rcases List.mem_append.mp hp with h1 | h2
                · exact hSub' p h1
                · exact hMono p (hSubR p h2)
              · intro p hp
                rw [← List.append_assoc] at hp
                rcases List.mem_append.mp hp with h1 | h2
                · rcases hNew p h1 with hOld | hFresh
                  · exact Or.inl (List.mem_append_left _ hOld)
                  · exact Or.inr hFresh
                · exact Or.inl (List.mem_append_right _ h2)
        · simp only [hLe, Bool.false_eq_true, ↓reduceIte]
          have hGt : compareRowid k ck = .gt := by
            cases hcmp : compareRowid k ck <;> simp [hcmp] at hLe ⊢
          have hkRest : tableKeyInBounds (some ck) hi k = true := by
            simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hk ⊢
            exact ⟨hGt, hk.2⟩
          have hSubC : ∀ p, p ∈ c.pages → p ∈ st.reserved :=
            fun p hp => hSub p (List.mem_append_left _ hp)
          have hSubR : ∀ p, p ∈ TableTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
            fun p hp => hSub p (List.mem_append_right _ hp)
          have hLeftGt : ∀ e ∈ AbsTable c, compareRowid k e.1 = .gt := by
            intro e he
            have heIn := tableTreeInv_all_inBounds hc e he
            simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at heIn
            have hckk : compareRowid ck k = .lt := cmp_lt_of_gt compareRowid_lawful hGt
            cases heck : compareRowid e.1 ck with
            | gt => exact absurd heck heIn.2
            | eq => exact cmp_gt_of_lt compareRowid_lawful (compareRowid_lawful.lt_of_eq_of_lt e.1 ck k heck hckk)
            | lt => exact cmp_gt_of_lt compareRowid_lawful (compareRowid_lawful.trans_lt e.1 ck k heck hckk)
          have hRec := insertTableCells_spec hCap rest r (v := v) hrest hkRest hOwn hNdParts.2.1 hSubR
          generalize hCall : insertTableCells cap rest r st k v = res at hRec ⊢
          rcases res with ⟨rest', r', st'⟩
          rcases hRec with ⟨hRInv, hRAbs, hOwn', hRNd, hRSub, hMono, hRNew⟩
          simp only [TableCellsPost, TableCellsInv, AbsTableCells, TableTree.cellsPages,
            List.append_assoc]
          refine ⟨⟨hck, hc, hRInv⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
          · rw [hRAbs, ← orderedMap_insert_append_right _ _ k v hLeftGt]
          · apply nodup_append_new hNdParts.1 hRNd
            intro p hpC hpR
            rcases hRNew p hpR with hOld | hFresh
            · exact hNdParts.2.2 p hpC p hOld rfl
            · exact hFresh (hSubC p hpC)
          · intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hMono p (hSubC p h1)
            · exact hRSub p h2
          · intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact Or.inl (List.mem_append_left _ h1)
            · rcases hRNew p h2 with hOld | hFresh
              · exact Or.inl (List.mem_append_right _ hOld)
              · exact Or.inr hFresh
  termination_by sizeOf cells + sizeOf r
end

end VSqlite.Proofs.BTree
