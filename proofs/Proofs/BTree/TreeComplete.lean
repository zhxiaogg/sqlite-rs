/-
  Kernel-checked Lean 4 proof of `validateTree_complete` (Phase 2.4).
-/
import Specs.BTree.Tree

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

private theorem validateTableGo_complete (g : PageGraph) :
    ∀ h t fuel vis lo hi,
      h < fuel →
      TableTreeInv lo hi h t →
      TableTreeMatchesGraph g t →
      t.pages.Nodup →
      (∀ q ∈ t.pages, q ∉ vis) →
      ∃ vis',
        validateTableGo g fuel vis lo hi t.rootPage = some (t, h, vis') ∧
        (∀ q, q ∈ vis' ↔ q ∈ t.pages ∨ q ∈ vis) := by
  intro h
  induction h with
  | zero =>
      intro t fuel vis lo hi hfuel hinv hmatch _ hdisj
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases t with
          | interior _ _ _ => simp [TableTreeInv] at hinv
          | leaf p entries =>
              simp only [TableTreeInv] at hinv
              rcases hmatch with ⟨hp1, hp2, hget⟩
              have hpvis : p ∉ vis := hdisj p (by simp [TableTree.pages])
              have hbad : ¬ (p = 0 ∨ p > g.pageCount ∨ p ∈ vis) := by
                intro hc
                rcases hc with rfl | hgt | hmem
                · omega
                · omega
                · exact hpvis hmem
              refine ⟨p :: vis, ?_, ?_⟩
              · simp [validateTableGo, TableTree.rootPage, hbad, hget, hinv]
              · intro q; simp [TableTree.pages]
  | succ h ih =>
      have ihCells : ∀ cells r fuel vis lo hi,
          h < fuel →
          TableCellsInv lo hi h cells r →
          TableCellsMatchGraph g cells →
          TableTreeMatchesGraph g r →
          (TableTree.cellsPages cells ++ r.pages).Nodup →
          (∀ q ∈ TableTree.cellsPages cells ++ r.pages, q ∉ vis) →
          ∃ vis',
            validateTableCells g fuel vis lo hi
              (cells.map (fun c => (c.1.rootPage, c.2))) r.rootPage =
              some (cells, r, h, vis') ∧
            (∀ q, q ∈ vis' ↔ q ∈ TableTree.cellsPages cells ++ r.pages ∨ q ∈ vis) := by
        intro cells
        induction cells with
        | nil =>
            intro r fuel vis lo hi hfuel hinv _ hmatchR hnodup hdisj
            simp only [TableCellsInv, TableTree.cellsPages, List.nil_append] at hinv hnodup hdisj ⊢
            obtain ⟨vis', hv, hmem⟩ := ih r fuel vis lo hi hfuel hinv hmatchR hnodup hdisj
            refine ⟨vis', ?_, hmem⟩
            simp [validateTableCells, hv]
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r fuel vis lo hi hfuel hinv hcm hmatchR hnodup hdisj
            simp only [TableCellsInv, TableCellsMatchGraph] at hinv hcm
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            rcases hcm with ⟨hmatchC, hcmR⟩
            simp only [TableTree.cellsPages, List.append_assoc] at hnodup hdisj ⊢
            rw [List.nodup_append] at hnodup
            rcases hnodup with ⟨hnodupC, hnodupR, hsep⟩
            have hdisjC : ∀ q ∈ c.pages, q ∉ vis := fun q hq =>
              hdisj q (List.mem_append_left _ hq)
            obtain ⟨vis1, hvC, hmemC⟩ :=
              ih c fuel vis lo (some k) hfuel hinvC hmatchC hnodupC hdisjC
            have hdisjR : ∀ q ∈ TableTree.cellsPages rest ++ r.pages, q ∉ vis1 := by
              intro q hq hqv1
              rcases (hmemC q).mp hqv1 with hqc | hqv
              · exact hsep q hqc q hq rfl
              · exact hdisj q (List.mem_append_right _ hq) hqv
            obtain ⟨vis2, hvR, hmemR⟩ :=
              ihRest r fuel vis1 (some k) hi hfuel hinvR hcmR hmatchR hnodupR hdisjR
            refine ⟨vis2, ?_, ?_⟩
            · simp [validateTableCells, hkb, hvC, hvR]
            · intro q
              rw [hmemR q, hmemC q]
              simp only [List.mem_append]
              exact ⟨fun h => by rcases h with (h | h) | h | h <;> simp [h],
                     fun h => by rcases h with (h | h | h) | h <;> simp [h]⟩
      intro t fuel vis lo hi hfuel hinv hmatch hnodup hdisj
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases t with
          | leaf _ _ => simp [TableTreeInv] at hinv
          | interior p cells r =>
              simp only [TableTreeInv, TableTreeMatchesGraph] at hinv hmatch
              rcases hmatch with ⟨hp1, hp2, hget, hcm, hmatchR⟩
              simp only [TableTree.pages, List.cons_append, List.nodup_cons] at hnodup
              rcases hnodup with ⟨hpNotIn, hnodupRest⟩
              have hpvis : p ∉ vis := hdisj p (by simp [TableTree.pages])
              have hbad : ¬ (p = 0 ∨ p > g.pageCount ∨ p ∈ vis) := by
                intro hc
                rcases hc with rfl | hgt | hmem
                · omega
                · omega
                · exact hpvis hmem
              have hdisjRest : ∀ q ∈ TableTree.cellsPages cells ++ r.pages, q ∉ p :: vis := by
                intro q hq hmem
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hqv
                · exact hpNotIn hq
                · exact hdisj q (by
                    simp only [TableTree.pages, List.cons_append, List.mem_cons]
                    exact Or.inr hq) hqv
              obtain ⟨vis', hvCells, hmemCells⟩ :=
                ihCells cells r fuel (p :: vis) lo hi (by omega) hinv hcm hmatchR
                  hnodupRest hdisjRest
              refine ⟨vis', ?_, ?_⟩
              · rw [TableTree.rootPage, validateTableGo]
                simp only [hbad, ↓reduceIte, hget]
                rw [hvCells]
              · intro q
                rw [hmemCells q]
                simp only [TableTree.pages, List.cons_append, List.mem_cons]
                exact ⟨fun h => by rcases h with h | rfl | h <;> simp [*],
                       fun h => by rcases h with (rfl | h) | h <;> simp [*]⟩

private theorem validateIndexGo_complete (g : PageGraph) :
    ∀ h t fuel vis lo hi,
      h < fuel →
      IndexTreeInv lo hi h t →
      IndexTreeMatchesGraph g t →
      t.pages.Nodup →
      (∀ q ∈ t.pages, q ∉ vis) →
      ∃ vis',
        validateIndexGo g fuel vis lo hi t.rootPage = some (t, h, vis') ∧
        (∀ q, q ∈ vis' ↔ q ∈ t.pages ∨ q ∈ vis) := by
  intro h
  induction h with
  | zero =>
      intro t fuel vis lo hi hfuel hinv hmatch _ hdisj
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases t with
          | interior _ _ _ => simp [IndexTreeInv] at hinv
          | leaf p entries =>
              simp only [IndexTreeInv] at hinv
              rcases hmatch with ⟨hp1, hp2, hget⟩
              have hpvis : p ∉ vis := hdisj p (by simp [IndexTree.pages])
              have hbad : ¬ (p = 0 ∨ p > g.pageCount ∨ p ∈ vis) := by
                intro hc
                rcases hc with rfl | hgt | hmem
                · omega
                · omega
                · exact hpvis hmem
              refine ⟨p :: vis, ?_, ?_⟩
              · simp [validateIndexGo, IndexTree.rootPage, hbad, hget, hinv]
              · intro q; simp [IndexTree.pages]
  | succ h ih =>
      have ihCells : ∀ cells r fuel vis lo hi,
          h < fuel →
          IndexCellsInv lo hi h cells r →
          IndexCellsMatchGraph g cells →
          IndexTreeMatchesGraph g r →
          (IndexTree.cellsPages cells ++ r.pages).Nodup →
          (∀ q ∈ IndexTree.cellsPages cells ++ r.pages, q ∉ vis) →
          ∃ vis',
            validateIndexCells g fuel vis lo hi
              (cells.map (fun c => (c.1.rootPage, c.2))) r.rootPage =
              some (cells, r, h, vis') ∧
            (∀ q, q ∈ vis' ↔ q ∈ IndexTree.cellsPages cells ++ r.pages ∨ q ∈ vis) := by
        intro cells
        induction cells with
        | nil =>
            intro r fuel vis lo hi hfuel hinv _ hmatchR hnodup hdisj
            simp only [IndexCellsInv, IndexTree.cellsPages, List.nil_append] at hinv hnodup hdisj ⊢
            obtain ⟨vis', hv, hmem⟩ := ih r fuel vis lo hi hfuel hinv hmatchR hnodup hdisj
            refine ⟨vis', ?_, hmem⟩
            simp [validateIndexCells, hv]
        | cons hd rest ihRest =>
            rcases hd with ⟨c, k⟩
            intro r fuel vis lo hi hfuel hinv hcm hmatchR hnodup hdisj
            simp only [IndexCellsInv, IndexCellsMatchGraph] at hinv hcm
            rcases hinv with ⟨hkb, hinvC, hinvR⟩
            rcases hcm with ⟨hmatchC, hcmR⟩
            simp only [IndexTree.cellsPages, List.append_assoc] at hnodup hdisj ⊢
            rw [List.nodup_append] at hnodup
            rcases hnodup with ⟨hnodupC, hnodupR, hsep⟩
            have hdisjC : ∀ q ∈ c.pages, q ∉ vis := fun q hq =>
              hdisj q (List.mem_append_left _ hq)
            obtain ⟨vis1, hvC, hmemC⟩ :=
              ih c fuel vis lo (some k) hfuel hinvC hmatchC hnodupC hdisjC
            have hdisjR : ∀ q ∈ IndexTree.cellsPages rest ++ r.pages, q ∉ vis1 := by
              intro q hq hqv1
              rcases (hmemC q).mp hqv1 with hqc | hqv
              · exact hsep q hqc q hq rfl
              · exact hdisj q (List.mem_append_right _ hq) hqv
            obtain ⟨vis2, hvR, hmemR⟩ :=
              ihRest r fuel vis1 (some k) hi hfuel hinvR hcmR hmatchR hnodupR hdisjR
            refine ⟨vis2, ?_, ?_⟩
            · simp [validateIndexCells, hkb, hvC, hvR]
            · intro q
              rw [hmemR q, hmemC q]
              simp only [List.mem_append]
              exact ⟨fun h => by rcases h with (h | h) | h | h <;> simp [h],
                     fun h => by rcases h with (h | h | h) | h <;> simp [h]⟩
      intro t fuel vis lo hi hfuel hinv hmatch hnodup hdisj
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases t with
          | leaf _ _ => simp [IndexTreeInv] at hinv
          | interior p cells r =>
              simp only [IndexTreeInv, IndexTreeMatchesGraph] at hinv hmatch
              rcases hmatch with ⟨hp1, hp2, hget, hcm, hmatchR⟩
              simp only [IndexTree.pages, List.cons_append, List.nodup_cons] at hnodup
              rcases hnodup with ⟨hpNotIn, hnodupRest⟩
              have hpvis : p ∉ vis := hdisj p (by simp [IndexTree.pages])
              have hbad : ¬ (p = 0 ∨ p > g.pageCount ∨ p ∈ vis) := by
                intro hc
                rcases hc with rfl | hgt | hmem
                · omega
                · omega
                · exact hpvis hmem
              have hdisjRest : ∀ q ∈ IndexTree.cellsPages cells ++ r.pages, q ∉ p :: vis := by
                intro q hq hmem
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | hqv
                · exact hpNotIn hq
                · exact hdisj q (by
                    simp only [IndexTree.pages, List.cons_append, List.mem_cons]
                    exact Or.inr hq) hqv
              obtain ⟨vis', hvCells, hmemCells⟩ :=
                ihCells cells r fuel (p :: vis) lo hi (by omega) hinv hcm hmatchR
                  hnodupRest hdisjRest
              refine ⟨vis', ?_, ?_⟩
              · rw [IndexTree.rootPage, validateIndexGo]
                simp only [hbad, ↓reduceIte, hget]
                rw [hvCells]
              · intro q
                rw [hmemCells q]
                simp only [IndexTree.pages, List.cons_append, List.mem_cons]
                exact ⟨fun h => by rcases h with h | rfl | h <;> simp [*],
                       fun h => by rcases h with (rfl | h) | h <;> simp [*]⟩

/-- Completeness of `validateTree` for Table B+Trees and Index B-Trees:
    any valid, duplicate-free tree embedded in `g` is accepted when `fuel > height`. -/
theorem validateTree_complete (g : PageGraph) (fuel : Nat) :
    (∀ t h, h < fuel → TableTreeInv none none h t → TableTreeMatchesGraph g t →
      t.pages.Nodup → validateTree g .table t.rootPage fuel = some (.table t h)) ∧
    (∀ t h, h < fuel → IndexTreeInv none none h t → IndexTreeMatchesGraph g t →
      t.pages.Nodup → validateTree g .index t.rootPage fuel = some (.index t h)) := by
  constructor
  · intro t h hfuel hinv hmatch hnodup
    obtain ⟨vis', hv, _⟩ :=
      validateTableGo_complete g h t fuel [] none none hfuel hinv hmatch hnodup (by simp)
    simp [validateTree, hv]
  · intro t h hfuel hinv hmatch hnodup
    obtain ⟨vis', hv, _⟩ :=
      validateIndexGo_complete g h t fuel [] none none hfuel hinv hmatch hnodup (by simp)
    simp [validateTree, hv]

end VSqlite.Proofs.BTree
