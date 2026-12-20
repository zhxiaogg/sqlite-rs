/-
  Kernel-checked Lean 4 proof of `validateTree_cycle_rejected` (Phase 2.4):
  if a `PageGraph` has any cycle reachable from `root`, `validateTree` rejects it
  for every `kind` and every `fuel`.
-/
import Specs.BTree.Tree
import Proofs.BTree.TreeSound

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Generic Acyclicity from Strict Ranking Function -/

private theorem no_cycle_of_strict_rank (g : PageGraph) (S : Nat → Prop) (rank : Nat → Nat)
    (hstep : ∀ x y, S x → PageEdge g x y → S y ∧ rank y < rank x) :
    ∀ root, S root → ¬ HasReachableCycle g root := by
  have hreach : ∀ u v, Reachable g u v → S u → S v ∧ rank v ≤ rank u := by
    intro u v hr
    induction hr with
    | refl _ =>
        intro hu; exact ⟨hu, Nat.le_refl _⟩
    | step hedge _ ih =>
        intro hu
        obtain ⟨hv, hlt⟩ := hstep _ _ hu hedge
        obtain ⟨hw, hle⟩ := ih hv
        exact ⟨hw, by omega⟩
  intro root hroot ⟨p, hrp, w, hpw, hrwp⟩
  obtain ⟨hp, _⟩ := hreach root p hrp hroot
  obtain ⟨hw, hlt⟩ := hstep p w hp hpw
  obtain ⟨_, hle⟩ := hreach w p hrwp hw
  omega

/-! ### TableTree Height Ranking -/

private def tablePageRank : Nat → TableTree → Nat → Nat
  | _, .leaf _ _, _ => 0
  | 0, .interior _ _ _, _ => 0
  | h + 1, .interior p cells r, q =>
      if q = p then h + 1
      else tableCellsRank h cells r q
where
  tableCellsRank (h : Nat) : List (TableTree × RowId) → TableTree → Nat → Nat
    | [], r, q => tablePageRank h r q
    | (c, _) :: rest, r, q =>
        if q ∈ c.pages then tablePageRank h c q
        else tableCellsRank h rest r q

private theorem tablePageRank_le : ∀ h t q, tablePageRank h t q ≤ h := by
  intro h
  induction h with
  | zero =>
      intro t q
      cases t <;> simp [tablePageRank]
  | succ h ih =>
      have ihCells : ∀ cells r q, tablePageRank.tableCellsRank h cells r q ≤ h := by
        intro cells
        induction cells with
        | nil => intro r q; simp only [tablePageRank.tableCellsRank]; exact ih r q
        | cons hd rest ihR =>
            rcases hd with ⟨c, _⟩
            intro r q
            simp only [tablePageRank.tableCellsRank]
            split
            · exact ih c q
            · exact ihR r q
      intro t q
      cases t with
      | leaf _ _ => simp [tablePageRank]
      | interior p cells r =>
          simp only [tablePageRank]
          split
          · exact Nat.le_refl _
          · exact Nat.le_succ_of_le (ihCells cells r q)

private theorem tableCellsRank_le (h : Nat) (cells : List (TableTree × RowId))
    (r : TableTree) (q : Nat) :
    tablePageRank.tableCellsRank h cells r q ≤ h := by
  induction cells with
  | nil => simp only [tablePageRank.tableCellsRank]; exact tablePageRank_le h r q
  | cons hd rest ih =>
      rcases hd with ⟨c, _⟩
      simp only [tablePageRank.tableCellsRank]
      split
      · exact tablePageRank_le h c q
      · exact ih

private theorem tableTree_rootPage_mem (t : TableTree) : t.rootPage ∈ t.pages := by
  cases t <;> simp [TableTree.rootPage, TableTree.pages]

private theorem tableCells_mem_pages_of_map {cells : List (TableTree × RowId)} {v : Nat} {k : RowId}
    (hmem : (v, k) ∈ cells.map (fun c => (c.1.rootPage, c.2))) :
    v ∈ TableTree.cellsPages cells := by
  induction cells with
  | nil => simp at hmem
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [List.map_cons, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [TableTree.cellsPages, List.mem_append]
      rcases hmem with ⟨rfl, _⟩ | hr
      · exact Or.inl (tableTree_rootPage_mem c)
      · exact Or.inr (ih hr)

private theorem tableTree_strict_rank (g : PageGraph) :
    ∀ h t lo hi x y,
      TableTreeInv lo hi h t →
      TableTreeMatchesGraph g t →
      t.pages.Nodup →
      x ∈ t.pages →
      PageEdge g x y →
      y ∈ t.pages ∧ tablePageRank h t y < tablePageRank h t x := by
  intro h
  induction h with
  | zero =>
      intro t lo hi x y hinv hmatch _ hx hedge
      cases t with
      | interior _ _ _ => simp [TableTreeInv] at hinv
      | leaf p entries =>
          simp only [TableTree.pages, List.mem_singleton] at hx
          subst hx
          rcases hmatch with ⟨_, _, hget⟩
          rcases hedge with ⟨_, _, hbody⟩
          simp [hget] at hbody
  | succ h ih =>
      have ihCells : ∀ cells r lo hi x y,
          TableCellsInv lo hi h cells r →
          TableCellsMatchGraph g cells →
          TableTreeMatchesGraph g r →
          (TableTree.cellsPages cells ++ r.pages).Nodup →
          x ∈ TableTree.cellsPages cells ++ r.pages →
          PageEdge g x y →
          y ∈ TableTree.cellsPages cells ++ r.pages ∧
          tablePageRank.tableCellsRank h cells r y <
            tablePageRank.tableCellsRank h cells r x := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi x y hinv _ hmatchR hnodup hx hedge
            simp only [TableCellsInv, TableTree.cellsPages, List.nil_append] at hinv hnodup hx ⊢
            simp only [tablePageRank.tableCellsRank]
            exact ih r lo hi x y hinv hmatchR hnodup hx hedge
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi x y hinv hcm hmatchR hnodup hx hedge
            simp only [TableCellsInv, TableCellsMatchGraph] at hinv hcm
            rcases hinv with ⟨_, hinvC, hinvR⟩
            rcases hcm with ⟨hmatchC, hcmR⟩
            simp only [TableTree.cellsPages, List.append_assoc] at hnodup hx ⊢
            rw [List.nodup_append] at hnodup
            rcases hnodup with ⟨hnodupC, hnodupR, hsep⟩
            rcases List.mem_append.mp hx with hxc | hxr
            · obtain ⟨hyc, hlt⟩ := ih c lo (some k) x y hinvC hmatchC hnodupC hxc hedge
              refine ⟨List.mem_append_left _ hyc, ?_⟩
              simp [tablePageRank.tableCellsRank, hxc, hyc, hlt]
            · have hxnc : x ∉ c.pages := fun hxc => hsep x hxc x hxr rfl
              obtain ⟨hyr, hlt⟩ := ihRest r (some k) hi x y hinvR hcmR hmatchR hnodupR hxr hedge
              have hync : y ∉ c.pages := fun hyc => hsep y hyc y hyr rfl
              refine ⟨List.mem_append_right _ hyr, ?_⟩
              simp [tablePageRank.tableCellsRank, hxnc, hync, hlt]
      intro t lo hi x y hinv hmatch hnodup hx hedge
      cases t with
      | leaf _ _ => simp [TableTreeInv] at hinv
      | interior p cells r =>
          simp only [TableTreeInv, TableTreeMatchesGraph] at hinv hmatch
          rcases hmatch with ⟨_, _, hget, hcm, hmatchR⟩
          simp only [TableTree.pages, List.cons_append, List.nodup_cons] at hnodup
          rcases hnodup with ⟨hpNotIn, hnodupRest⟩
          simp only [TableTree.pages, List.cons_append, List.mem_cons] at hx ⊢
          rcases hx with rfl | hxRest
          · -- Edge from root `x` to one of its direct children `y`
            rcases hedge with ⟨_, _, hbody⟩
            rw [hget] at hbody
            have hyRest : y ∈ TableTree.cellsPages cells ++ r.pages := by
              rcases hbody with ⟨k, hmem⟩ | rfl
              · exact List.mem_append_left _ (tableCells_mem_pages_of_map hmem)
              · exact List.mem_append_right _ (tableTree_rootPage_mem r)
            have hyx : y ≠ x := fun hEq => hpNotIn (hEq ▸ hyRest)
            refine ⟨Or.inr hyRest, ?_⟩
            simp only [tablePageRank, ↓reduceIte, hyx]
            have hle := tableCellsRank_le h cells r y
            omega
          · -- Edge inside `cells ++ r`
            have hxp : x ≠ p := fun hEq => hpNotIn (hEq ▸ hxRest)
            obtain ⟨hyRest, hlt⟩ := ihCells cells r lo hi x y hinv hcm hmatchR hnodupRest hxRest hedge
            have hyp : y ≠ p := fun hEq => hpNotIn (hEq ▸ hyRest)
            refine ⟨Or.inr hyRest, ?_⟩
            simp [tablePageRank, hxp, hyp, hlt]

/-! ### IndexTree Height Ranking -/

private def indexPageRank : Nat → IndexTree → Nat → Nat
  | _, .leaf _ _, _ => 0
  | 0, .interior _ _ _, _ => 0
  | h + 1, .interior p cells r, q =>
      if q = p then h + 1
      else indexCellsRank h cells r q
where
  indexCellsRank (h : Nat) : List (IndexTree × IndexKey) → IndexTree → Nat → Nat
    | [], r, q => indexPageRank h r q
    | (c, _) :: rest, r, q =>
        if q ∈ c.pages then indexPageRank h c q
        else indexCellsRank h rest r q

private theorem indexPageRank_le : ∀ h t q, indexPageRank h t q ≤ h := by
  intro h
  induction h with
  | zero =>
      intro t q
      cases t <;> simp [indexPageRank]
  | succ h ih =>
      have ihCells : ∀ cells r q, indexPageRank.indexCellsRank h cells r q ≤ h := by
        intro cells
        induction cells with
        | nil => intro r q; simp only [indexPageRank.indexCellsRank]; exact ih r q
        | cons hd rest ihR =>
            rcases hd with ⟨c, _⟩
            intro r q
            simp only [indexPageRank.indexCellsRank]
            split
            · exact ih c q
            · exact ihR r q
      intro t q
      cases t with
      | leaf _ _ => simp [indexPageRank]
      | interior p cells r =>
          simp only [indexPageRank]
          split
          · exact Nat.le_refl _
          · exact Nat.le_succ_of_le (ihCells cells r q)

private theorem indexCellsRank_le (h : Nat) (cells : List (IndexTree × IndexKey))
    (r : IndexTree) (q : Nat) :
    indexPageRank.indexCellsRank h cells r q ≤ h := by
  induction cells with
  | nil => simp only [indexPageRank.indexCellsRank]; exact indexPageRank_le h r q
  | cons hd rest ih =>
      rcases hd with ⟨c, _⟩
      simp only [indexPageRank.indexCellsRank]
      split
      · exact indexPageRank_le h c q
      · exact ih

private theorem indexTree_rootPage_mem (t : IndexTree) : t.rootPage ∈ t.pages := by
  cases t <;> simp [IndexTree.rootPage, IndexTree.pages]

private theorem indexCells_mem_pages_of_map {cells : List (IndexTree × IndexKey)} {v : Nat}
    {k : IndexKey} (hmem : (v, k) ∈ cells.map (fun c => (c.1.rootPage, c.2))) :
    v ∈ IndexTree.cellsPages cells := by
  induction cells with
  | nil => simp at hmem
  | cons hd rest ih =>
      rcases hd with ⟨c, ck⟩
      simp only [List.map_cons, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [IndexTree.cellsPages, List.mem_append]
      rcases hmem with ⟨rfl, _⟩ | hr
      · exact Or.inl (indexTree_rootPage_mem c)
      · exact Or.inr (ih hr)

private theorem indexTree_strict_rank (g : PageGraph) :
    ∀ h t lo hi x y,
      IndexTreeInv lo hi h t →
      IndexTreeMatchesGraph g t →
      t.pages.Nodup →
      x ∈ t.pages →
      PageEdge g x y →
      y ∈ t.pages ∧ indexPageRank h t y < indexPageRank h t x := by
  intro h
  induction h with
  | zero =>
      intro t lo hi x y hinv hmatch _ hx hedge
      cases t with
      | interior _ _ _ => simp [IndexTreeInv] at hinv
      | leaf p entries =>
          simp only [IndexTree.pages, List.mem_singleton] at hx
          subst hx
          rcases hmatch with ⟨_, _, hget⟩
          rcases hedge with ⟨_, _, hbody⟩
          simp [hget] at hbody
  | succ h ih =>
      have ihCells : ∀ cells r lo hi x y,
          IndexCellsInv lo hi h cells r →
          IndexCellsMatchGraph g cells →
          IndexTreeMatchesGraph g r →
          (IndexTree.cellsPages cells ++ r.pages).Nodup →
          x ∈ IndexTree.cellsPages cells ++ r.pages →
          PageEdge g x y →
          y ∈ IndexTree.cellsPages cells ++ r.pages ∧
          indexPageRank.indexCellsRank h cells r y <
            indexPageRank.indexCellsRank h cells r x := by
        intro cells
        induction cells with
        | nil =>
            intro r lo hi x y hinv _ hmatchR hnodup hx hedge
            simp only [IndexCellsInv, IndexTree.cellsPages, List.nil_append] at hinv hnodup hx ⊢
            simp only [indexPageRank.indexCellsRank]
            exact ih r lo hi x y hinv hmatchR hnodup hx hedge
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r lo hi x y hinv hcm hmatchR hnodup hx hedge
            simp only [IndexCellsInv, IndexCellsMatchGraph] at hinv hcm
            rcases hinv with ⟨_, hinvC, hinvR⟩
            rcases hcm with ⟨hmatchC, hcmR⟩
            simp only [IndexTree.cellsPages, List.append_assoc] at hnodup hx ⊢
            rw [List.nodup_append] at hnodup
            rcases hnodup with ⟨hnodupC, hnodupR, hsep⟩
            rcases List.mem_append.mp hx with hxc | hxr
            · obtain ⟨hyc, hlt⟩ := ih c lo (some k) x y hinvC hmatchC hnodupC hxc hedge
              refine ⟨List.mem_append_left _ hyc, ?_⟩
              simp [indexPageRank.indexCellsRank, hxc, hyc, hlt]
            · have hxnc : x ∉ c.pages := fun hxc => hsep x hxc x hxr rfl
              obtain ⟨hyr, hlt⟩ := ihRest r (some k) hi x y hinvR hcmR hmatchR hnodupR hxr hedge
              have hync : y ∉ c.pages := fun hyc => hsep y hyc y hyr rfl
              refine ⟨List.mem_append_right _ hyr, ?_⟩
              simp [indexPageRank.indexCellsRank, hxnc, hync, hlt]
      intro t lo hi x y hinv hmatch hnodup hx hedge
      cases t with
      | leaf _ _ => simp [IndexTreeInv] at hinv
      | interior p cells r =>
          simp only [IndexTreeInv, IndexTreeMatchesGraph] at hinv hmatch
          rcases hmatch with ⟨_, _, hget, hcm, hmatchR⟩
          simp only [IndexTree.pages, List.cons_append, List.nodup_cons] at hnodup
          rcases hnodup with ⟨hpNotIn, hnodupRest⟩
          simp only [IndexTree.pages, List.cons_append, List.mem_cons] at hx ⊢
          rcases hx with rfl | hxRest
          · rcases hedge with ⟨_, _, hbody⟩
            rw [hget] at hbody
            have hyRest : y ∈ IndexTree.cellsPages cells ++ r.pages := by
              rcases hbody with ⟨k, hmem⟩ | rfl
              · exact List.mem_append_left _ (indexCells_mem_pages_of_map hmem)
              · exact List.mem_append_right _ (indexTree_rootPage_mem r)
            have hyx : y ≠ x := fun hEq => hpNotIn (hEq ▸ hyRest)
            refine ⟨Or.inr hyRest, ?_⟩
            simp only [indexPageRank, ↓reduceIte, hyx]
            have hle := indexCellsRank_le h cells r y
            omega
          · have hxp : x ≠ p := fun hEq => hpNotIn (hEq ▸ hxRest)
            obtain ⟨hyRest, hlt⟩ := ihCells cells r lo hi x y hinv hcm hmatchR hnodupRest hxRest hedge
            have hyp : y ≠ p := fun hEq => hpNotIn (hEq ▸ hyRest)
            refine ⟨Or.inr hyRest, ?_⟩
            simp [indexPageRank, hxp, hyp, hlt]

/-- Cycle rejection theorem: any `PageGraph` containing a cycle reachable from `root`
    is unconditionally rejected (`none`) by `validateTree` for all `kind` and `fuel`. -/
theorem validateTree_cycle_rejected (g : PageGraph) (kind : TreeKind) (root fuel : Nat)
    (hcyc : HasReachableCycle g root) :
    validateTree g kind root fuel = none := by
  cases hval : validateTree g kind root fuel with
  | none => rfl
  | some vt =>
      exfalso
      have hsound := validateTree_sound g kind root fuel vt hval
      cases vt with
      | table t h =>
          rcases hsound with ⟨hinv, rfl, _, _, hnodup, hmatch⟩
          exact no_cycle_of_strict_rank g (fun q => q ∈ t.pages) (tablePageRank h t)
            (fun x y hx hedge => tableTree_strict_rank g h t none none x y hinv hmatch hnodup hx hedge)
            t.rootPage (tableTree_rootPage_mem t) hcyc
      | index t h =>
          rcases hsound with ⟨hinv, rfl, _, _, hnodup, hmatch⟩
          exact no_cycle_of_strict_rank g (fun q => q ∈ t.pages) (indexPageRank h t)
            (fun x y hx hedge => indexTree_strict_rank g h t none none x y hinv hmatch hnodup hx hedge)
            t.rootPage (indexTree_rootPage_mem t) hcyc

end VSqlite.Proofs.BTree
