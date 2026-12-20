/-
  Kernel-checked Lean 4 proofs for Index B-Tree (`0x02`/`0x0A`) interior insertion,
  interior key replacement, promoted-key splits, cascading splits, `AbsIndex` refinement,
  `OwnershipInv`, and `AcyclicIndex` (Phase 2.5 — Module 4 of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Insert
import Proofs.BTree.InsertTreeHelpers

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Interior Index Split & Key-Equality Bounds Helpers -/

private theorem indexTreeInv_mono_lo_eq {a b : IndexKey} {hi : Option IndexKey} {h : Nat}
    {t : IndexTree} (heq : compareRecordBinary a b = .eq)
    (hv : IndexTreeInv (some a) hi h t) : IndexTreeInv (some b) hi h t := by
  match h, t with
  | 0, .leaf _ entries =>
      simp only [IndexTreeInv] at hv ⊢
      cases entries with
      | nil => rfl
      | cons hd tl =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, hv.2⟩
          apply indexKeyInBounds_mono_lo _ hv.1
          dsimp only; rw [heq]; decide
  | _ + 1, .leaf _ _ => simp only [IndexTreeInv] at hv
  | 0, .interior _ _ _ => simp only [IndexTreeInv] at hv
  | h + 1, .interior _ cells r =>
      simp only [IndexTreeInv] at hv ⊢
      cases cells with
      | nil =>
          simp only [IndexCellsInv] at hv ⊢
          exact indexTreeInv_mono_lo_eq heq hv
      | cons hd rest =>
          rcases hd with ⟨c, ck⟩
          simp only [IndexCellsInv] at hv ⊢
          rcases hv with ⟨hck, hc, hrest⟩
          refine ⟨?_, indexTreeInv_mono_lo_eq heq hc, hrest⟩
          apply indexKeyInBounds_mono_lo _ hck
          dsimp only; rw [heq]; decide

private theorem indexTreeInv_mono_hi_eq {lo : Option IndexKey} {a b : IndexKey} {h : Nat}
    {t : IndexTree} (heq : compareRecordBinary a b = .eq)
    (hv : IndexTreeInv lo (some a) h t) : IndexTreeInv lo (some b) h t := by
  match h, t with
  | 0, .leaf _ entries =>
      simp only [IndexTreeInv] at hv ⊢
      have go : ∀ {lo' : Option IndexKey} {es : List IndexKey},
          indexLeafEntriesValid lo' (some a) es = true →
          indexLeafEntriesValid lo' (some b) es = true := by
        intro lo' es hes
        induction es generalizing lo' with
        | nil => rfl
        | cons hd tl ih =>
            simp only [indexLeafEntriesValid, Bool.and_eq_true] at hes ⊢
            refine ⟨?_, ih hes.2⟩
            apply indexKeyInBounds_mono_hi _ hes.1
            dsimp only; rw [heq]; decide
      exact go hv
  | _ + 1, .leaf _ _ => simp only [IndexTreeInv] at hv
  | 0, .interior _ _ _ => simp only [IndexTreeInv] at hv
  | h + 1, .interior _ cells r =>
      simp only [IndexTreeInv] at hv ⊢
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' (some a) h cs r →
          IndexCellsInv lo' (some b) h cs r := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [IndexCellsInv] at hcs ⊢
            exact indexTreeInv_mono_hi_eq heq hcs
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [IndexCellsInv] at hcs ⊢
            rcases hcs with ⟨hck, hc, hrest⟩
            refine ⟨?_, hc, ih hrest⟩
            apply indexKeyInBounds_mono_hi _ hck
            dsimp only; rw [heq]; decide
      exact go hv

private theorem splitIndexInteriorCells_spec {lo hi : Option IndexKey} {h : Nat}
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

/-! ### 2. Post-Conditions & Leaf Insertion Spec -/

/-- Post-condition for `insertIndexGo`. -/
def IndexGoPost (lo hi : Option IndexKey) (h : Nat) (t : IndexTree) (st : OwnershipState)
    (k : IndexKey) : IndexInsertRes → Prop
  | .same t' st' =>
      IndexTreeInv lo hi h t' ∧
      AbsIndex t' = OrderedMap.insert compareRecordBinary k () (AbsIndex t) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      t'.pages.Nodup ∧
      (∀ p, p ∈ t'.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ t'.pages → p ∈ t.pages ∨ p ∉ st.reserved) ∧
      t'.rootPage = t.rootPage
  | .split l sep r st' =>
      indexKeyInBounds lo hi sep = true ∧
      IndexTreeInv lo (some sep) h l ∧
      IndexTreeInv (some sep) hi h r ∧
      AbsIndex l ++ [(sep, ())] ++ AbsIndex r =
        OrderedMap.insert compareRecordBinary k () (AbsIndex t) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      (l.pages ++ r.pages).Nodup ∧
      (∀ p, p ∈ l.pages ++ r.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ l.pages ++ r.pages → p ∈ t.pages ∨ p ∉ st.reserved) ∧
      l.rootPage = t.rootPage

/-- Post-condition for `insertIndexCells`. -/
def IndexCellsPost (lo hi : Option IndexKey) (h : Nat)
    (cells : List (IndexTree × IndexKey)) (r : IndexTree) (st : OwnershipState)
    (k : IndexKey) :
    List (IndexTree × IndexKey) × IndexTree × OwnershipState → Prop
  | (cells', r', st') =>
      IndexCellsInv lo hi h cells' r' ∧
      AbsIndexCells cells' ++ AbsIndex r' =
        OrderedMap.insert compareRecordBinary k () (AbsIndexCells cells ++ AbsIndex r) ∧
      OwnershipInv st'.pageCount st'.reserved st'.free ∧
      (IndexTree.cellsPages cells' ++ r'.pages).Nodup ∧
      (∀ p, p ∈ IndexTree.cellsPages cells' ++ r'.pages → p ∈ st'.reserved) ∧
      (∀ p, p ∈ st.reserved → p ∈ st'.reserved) ∧
      (∀ p, p ∈ IndexTree.cellsPages cells' ++ r'.pages →
        p ∈ IndexTree.cellsPages cells ++ r.pages ∨ p ∉ st.reserved)

private theorem insertIndexLeaf_spec {cap p : Nat} {lo hi : Option IndexKey}
    {entries : List IndexKey} {st : OwnershipState} {k : IndexKey}
    (hCap : 2 ≤ cap)
    (hv : indexLeafEntriesValid lo hi entries = true)
    (hk : indexKeyInBounds lo hi k = true)
    (hOwn : OwnershipInv st.pageCount st.reserved st.free)
    (hpRes : p ∈ st.reserved) :
    IndexGoPost lo hi 0 (.leaf p entries) st k (insertIndexLeaf cap p entries st k) := by
  unfold insertIndexLeaf
  have hIns := indexLeafEntriesValid_insert hv hk
  by_cases hLen : (insertIndexKey k entries).length ≤ cap
  · simp only [hLen, ↓reduceIte, IndexGoPost, IndexTreeInv, AbsIndex, IndexTree.pages,
      IndexTree.rootPage]
    refine ⟨hIns, insertIndexKey_map_eq_orderedMap_insert k entries, hOwn, by simp, ?_,
      fun _ h => h, ?_, trivial⟩
    · intro q hq; rw [List.mem_singleton.mp hq]; exact hpRes
    · intro q hq; exact Or.inl hq
  · simp only [hLen, ↓reduceIte]
    have hGt : cap < (insertIndexKey k entries).length := Nat.lt_of_not_le hLen
    have hMidLt : (insertIndexKey k entries).length / 2 < (insertIndexKey k entries).length := by omega
    have hSp := indexLeafEntriesValid_split hIns hMidLt
    have hAl := allocPageOwn_preserves_inv st hOwn
    rcases hSp with ⟨hSep, hL, hR, hApp⟩
    rcases hAl with ⟨hOwn', hpRNot, hpRIn, hMono⟩
    simp only [IndexGoPost, IndexTreeInv, AbsIndex, IndexTree.pages, IndexTree.rootPage,
      List.cons_append, List.nil_append]
    refine ⟨hSep, hL, hR, ?_, hOwn', ?_, ?_, hMono, ?_, trivial⟩
    · have hEq := congrArg (List.map (fun x => (x, ()))) hApp
      simp only [List.map_append, List.map_cons] at hEq
      rw [← insertIndexKey_map_eq_orderedMap_insert k entries, ← hEq]
      simp [splitIndexLeafEntries]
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

/-! ### 3. Main Structural Induction (`insertIndexGo_spec` & `insertIndexCells_spec`) -/

mutual
  theorem insertIndexGo_spec {cap : Nat} (hCap : 2 ≤ cap)
      {h : Nat} {lo hi : Option IndexKey} (t : IndexTree) {st : OwnershipState}
      {k : IndexKey}
      (hv : IndexTreeInv lo hi h t)
      (hk : indexKeyInBounds lo hi k = true)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : t.pages.Nodup)
      (hSub : ∀ p, p ∈ t.pages → p ∈ st.reserved) :
      IndexGoPost lo hi h t st k (insertIndexGo cap t st k) := by
    match h, t with
    | 0, .leaf p entries =>
        simp only [IndexTreeInv] at hv
        rw [insertIndexGo]
        exact insertIndexLeaf_spec hCap hv hk hOwn (hSub p (by simp [IndexTree.pages]))
    | _ + 1, .leaf _ _ => simp only [IndexTreeInv] at hv
    | 0, .interior _ _ _ => simp only [IndexTreeInv] at hv
    | h + 1, .interior p cells r =>
        simp only [IndexTreeInv] at hv
        rw [insertIndexGo]
        simp only [IndexTree.pages, List.cons_append, List.nodup_cons] at hNd
        rcases hNd with ⟨hpNotChild, hChildNd⟩
        have hpRes : p ∈ st.reserved := hSub p (by simp [IndexTree.pages])
        have hChildSub : ∀ q, q ∈ IndexTree.cellsPages cells ++ r.pages → q ∈ st.reserved :=
          fun q hq => hSub q (by simp [IndexTree.pages, hq])
        have hRes := insertIndexCells_spec hCap cells r hv hk hOwn hChildNd hChildSub
        generalize hCall : insertIndexCells cap cells r st k = res at hRes ⊢
        rcases res with ⟨cells', r', st'⟩
        rcases hRes with ⟨hCInv, hCAbs, hOwn', hCNd, hCSub, hMono, hCNew⟩
        have hpNotChild' : p ∉ IndexTree.cellsPages cells' ++ r'.pages := by
          intro hpIn
          rcases hCNew p hpIn with hpOld | hpNotOld
          · exact hpNotChild hpOld
          · exact hpNotOld hpRes
        by_cases hLen : cells'.length ≤ cap
        · simp only [hLen, ↓reduceIte, IndexGoPost, IndexTreeInv, AbsIndex, IndexTree.pages,
            IndexTree.rootPage, List.cons_append]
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
          have hMidLt : cells'.length / 2 < cells'.length := by omega
          have hAl := allocPageOwn_preserves_inv st' hOwn'
          rcases hAl with ⟨hOwn'', hpRNot', hpRIn'', hMono'⟩
          have hSp := splitIndexInteriorCells_spec (pL := p) (pR := (allocPageOwn st').2) hCInv hMidLt
          generalize hSplit : splitIndexInteriorCells p (allocPageOwn st').2 cells' r' (cells'.length / 2) = sp at hSp ⊢
          rcases sp with ⟨lTree, sep, rTree⟩
          rcases hSp with ⟨hSep, hL, hR, hAbs, hPagesTail, hLRoot, hRRoot⟩
          have hLPages : lTree.pages = p :: lTree.pages.tail := by
            cases lTree <;> simp [IndexTree.rootPage, IndexTree.pages] at hLRoot ⊢ <;> exact hLRoot
          have hRPages : rTree.pages = (allocPageOwn st').2 :: rTree.pages.tail := by
            cases rTree <;> simp [IndexTree.rootPage, IndexTree.pages] at hRRoot ⊢ <;> exact hRRoot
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
          simp only [IndexGoPost]
          refine ⟨hSep, hL, hR, hAbs.trans hCAbs, hOwn'', hAppNd, ?_,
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
              · exact Or.inl (by simp [IndexTree.pages])
              · rcases hCNew q (hPagesTail ▸ List.mem_append_left _ h1') with hOld | hNew
                · exact Or.inl (by simp [IndexTree.pages, hOld])
                · exact Or.inr hNew
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact Or.inr (fun hIn => hpRNot' (hMono _ hIn))
              · rcases hCNew q (hPagesTail ▸ List.mem_append_right _ h2') with hOld | hNew
                · exact Or.inl (by simp [IndexTree.pages, hOld])
                · exact Or.inr hNew
  termination_by sizeOf t

  theorem insertIndexCells_spec {cap : Nat} (hCap : 2 ≤ cap)
      {h : Nat} {lo hi : Option IndexKey} (cells : List (IndexTree × IndexKey)) (r : IndexTree)
      {st : OwnershipState} {k : IndexKey}
      (hv : IndexCellsInv lo hi h cells r)
      (hk : indexKeyInBounds lo hi k = true)
      (hOwn : OwnershipInv st.pageCount st.reserved st.free)
      (hNd : (IndexTree.cellsPages cells ++ r.pages).Nodup)
      (hSub : ∀ p, p ∈ IndexTree.cellsPages cells ++ r.pages → p ∈ st.reserved) :
      IndexCellsPost lo hi h cells r st k (insertIndexCells cap cells r st k) := by
    match cells with
    | [] =>
        simp only [IndexCellsInv] at hv
        rw [insertIndexCells]
        simp only [IndexTree.cellsPages, List.nil_append] at hNd hSub
        have hGo := insertIndexGo_spec hCap r hv hk hOwn hNd hSub
        generalize hCall : insertIndexGo cap r st k = res at hGo ⊢
        cases res with
        | same r' st' =>
            rcases hGo with ⟨hInv, hAbs, hOwn', hNd', hSub', hMono, hNew, _⟩
            simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
              List.nil_append]
            exact ⟨hInv, hAbs, hOwn', hNd', hSub', hMono, hNew⟩
        | split l sep r' st' =>
            rcases hGo with ⟨hSep, hL, hR, hAbs, hOwn', hNd', hSub', hMono, hNew, _⟩
            simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
              List.nil_append, List.append_nil]
            exact ⟨⟨hSep, hL, hR⟩, hAbs, hOwn', hNd', hSub', hMono, hNew⟩
    | (c, ck) :: rest =>
        simp only [IndexCellsInv] at hv
        rcases hv with ⟨hck, hc, hrest⟩
        rw [insertIndexCells]
        simp only [IndexTree.cellsPages, List.append_assoc] at hNd hSub
        have hNdParts := List.nodup_append.mp hNd
        cases hcmp : compareRecordBinary k ck with
        | eq =>
            have hckk : compareRecordBinary ck k = .eq := cmp_eq_symm compareRecordBinary_lawful hcmp
            have hLeftGt : ∀ e ∈ AbsIndex c, compareRecordBinary k e.1 = .gt := by
              intro e he
              have heIn := indexTreeInv_all_inBounds hc e he
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at heIn
              exact cmp_gt_of_lt compareRecordBinary_lawful
                (compareRecordBinary_lawful.lt_of_lt_of_eq e.1 ck k heIn.2 hckk)
            have hRestEq : IndexCellsInv (some k) hi h rest r := by
              have hInt : IndexTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
                simp only [IndexTreeInv]; exact hrest
              have hInt' := indexTreeInv_mono_lo_eq hckk hInt
              simp only [IndexTreeInv] at hInt'
              exact hInt'
            simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
              List.append_assoc]
            refine ⟨⟨hk, indexTreeInv_mono_hi_eq hckk hc, hRestEq⟩, ?_, hOwn, hNd, hSub,
              fun _ h => h, fun _ h => Or.inl h⟩
            rw [orderedMap_insert_append_right _ _ k () hLeftGt]
            simp [OrderedMap.insert, hcmp]
        | lt =>
            have hkC : indexKeyInBounds lo (some ck) k = true := by
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hk ⊢
              exact ⟨hk.1, hcmp⟩
            have hSubC : ∀ p, p ∈ c.pages → p ∈ st.reserved :=
              fun p hp => hSub p (List.mem_append_left _ hp)
            have hSubR : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
              fun p hp => hSub p (List.mem_append_right _ hp)
            have hRightLt : ∀ e ∈ (ck, ()) :: (AbsIndexCells rest ++ AbsIndex r),
                compareRecordBinary k e.1 = .lt := by
              intro e he
              rcases List.mem_cons.mp he with rfl | heRest
              · exact hcmp
              · have hInt : IndexTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
                  simp only [IndexTreeInv]; exact hrest
                have heIn := indexTreeInv_all_inBounds hInt e heRest
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at heIn
                exact compareRecordBinary_lawful.trans_lt k ck e.1 hcmp
                  (cmp_lt_of_gt compareRecordBinary_lawful heIn.1)
            have hGo := insertIndexGo_spec hCap c hc hkC hOwn hNdParts.1 hSubC
            generalize hCall : insertIndexGo cap c st k = res at hGo ⊢
            cases res with
            | same c' st' =>
                rcases hGo with ⟨hInv', hAbs', hOwn', hNd', hSub', hMono, hNew, _⟩
                simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc, List.singleton_append]
                refine ⟨⟨hck, hInv', hrest⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
                · rw [List.cons_append, hAbs', ← orderedMap_insert_append_left _ _ k () hRightLt]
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
                rcases hGo with ⟨hSepC, hL, hR, hAbs', hOwn', hNd', hSub', hMono, hNew, _⟩
                have hSepLo : indexKeyInBounds lo hi sep = true := by
                  apply indexKeyInBounds_mono_hi _ hSepC
                  cases hi with
                  | none => trivial
                  | some u =>
                      simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                      dsimp only; rw [hck.2]; decide
                have hckSep : indexKeyInBounds (some sep) hi ck = true := by
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck hSepC ⊢
                  exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hSepC.2, hck.2⟩
                simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
                  List.append_assoc, List.singleton_append]
                refine ⟨⟨hSepLo, hL, hckSep, hR, hrest⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
                · simp only [List.cons_append]
                  have hAbs2 : AbsIndex l ++ (sep, ()) :: (AbsIndex r' ++ (ck, ()) :: (AbsIndexCells rest ++ AbsIndex r)) =
                      (AbsIndex l ++ [(sep, ())] ++ AbsIndex r') ++ (ck, ()) :: (AbsIndexCells rest ++ AbsIndex r) := by
                    simp [List.append_assoc]
                  rw [List.append_assoc (AbsIndex r'), List.cons_append, hAbs2, hAbs',
                    ← orderedMap_insert_append_left _ _ k () hRightLt]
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
        | gt =>
            have hkRest : indexKeyInBounds (some ck) hi k = true := by
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hk ⊢
              exact ⟨hcmp, hk.2⟩
            have hSubC : ∀ p, p ∈ c.pages → p ∈ st.reserved :=
              fun p hp => hSub p (List.mem_append_left _ hp)
            have hSubR : ∀ p, p ∈ IndexTree.cellsPages rest ++ r.pages → p ∈ st.reserved :=
              fun p hp => hSub p (List.mem_append_right _ hp)
            have hLeftGt : ∀ e ∈ AbsIndex c ++ [(ck, ())], compareRecordBinary k e.1 = .gt := by
              intro e he
              rcases List.mem_append.mp he with hec | hek
              · have heIn := indexTreeInv_all_inBounds hc e hec
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at heIn
                exact cmp_gt_of_lt compareRecordBinary_lawful
                  (compareRecordBinary_lawful.trans_lt e.1 ck k heIn.2
                    (cmp_lt_of_gt compareRecordBinary_lawful hcmp))
              · rw [List.mem_singleton.mp hek]; exact hcmp
            have hRec := insertIndexCells_spec hCap rest r hrest hkRest hOwn hNdParts.2.1 hSubR
            generalize hCall : insertIndexCells cap rest r st k = res at hRec ⊢
            rcases res with ⟨rest', r', st'⟩
            rcases hRec with ⟨hRInv, hRAbs, hOwn', hRNd, hRSub, hMono, hRNew⟩
            simp only [IndexCellsPost, IndexCellsInv, AbsIndexCells, IndexTree.cellsPages,
              List.append_assoc]
            refine ⟨⟨hck, hc, hRInv⟩, ?_, hOwn', ?_, ?_, hMono, ?_⟩
            · rw [← List.append_assoc (AbsIndex c), ← List.append_assoc (AbsIndex c),
                hRAbs, ← orderedMap_insert_append_right _ _ k () hLeftGt]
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
