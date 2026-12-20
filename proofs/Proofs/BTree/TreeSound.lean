/-
  Kernel-checked Lean 4 proof of `validateTree_sound` (Phase 2.4).
-/
import Specs.BTree.Tree

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

private theorem validateTableGo_sound (g : PageGraph) :
    ∀ fuel vis lo hi p t h vis',
      validateTableGo g fuel vis lo hi p = some (t, h, vis') →
      TableTreeInv lo hi h t ∧
      t.rootPage = p ∧
      t.height = h ∧
      (∀ q ∈ t.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
      t.pages.Nodup ∧
      (∀ q ∈ t.pages, q ∉ vis) ∧
      (∀ q, q ∈ vis' ↔ q ∈ t.pages ∨ q ∈ vis) ∧
      TableTreeMatchesGraph g t := by
  intro fuel
  induction fuel with
  | zero =>
      intro vis lo hi p t h vis' hval
      simp [validateTableGo] at hval
  | succ fuel ih =>
      have ihCells : ∀ cells right vis lo hi builtCells rTree ch vis',
          validateTableCells g fuel vis lo hi cells right =
            some (builtCells, rTree, ch, vis') →
          TableCellsInv lo hi ch builtCells rTree ∧
          rTree.height = ch ∧
          builtCells.map (fun c => (c.1.rootPage, c.2)) = cells ∧
          rTree.rootPage = right ∧
          (∀ q ∈ TableTree.cellsPages builtCells ++ rTree.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
          (TableTree.cellsPages builtCells ++ rTree.pages).Nodup ∧
          (∀ q ∈ TableTree.cellsPages builtCells ++ rTree.pages, q ∉ vis) ∧
          (∀ q, q ∈ vis' ↔ q ∈ TableTree.cellsPages builtCells ++ rTree.pages ∨ q ∈ vis) ∧
          TableCellsMatchGraph g builtCells ∧
          TableTreeMatchesGraph g rTree := by
        intro cells
        induction cells with
        | nil =>
            intro right vis lo hi builtCells rTree ch vis' hval
            simp only [validateTableCells] at hval
            cases hg : validateTableGo g fuel vis lo hi right with
            | none => simp [hg] at hval
            | some res =>
                rcases res with ⟨rt, rh, v'⟩
                simp only [hg, Option.some.injEq, Prod.mk.injEq] at hval
                rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨hinv, hroot, hh, hrange, hnodup, hdisj, hmem, hmatch⟩ :=
                  ih vis lo hi right rt rh v' hg
                refine ⟨?_, hh, rfl, hroot, ?_, ?_, ?_, ?_, ?_, hmatch⟩
                · simpa [TableCellsInv] using hinv
                · simpa [TableTree.cellsPages] using hrange
                · simpa [TableTree.cellsPages] using hnodup
                · simpa [TableTree.cellsPages] using hdisj
                · simpa [TableTree.cellsPages] using hmem
                · simp [TableCellsMatchGraph]
        | cons hd rest ihRest =>
            rcases hd with ⟨cp, k⟩
            intro right vis lo hi builtCells rTree ch vis' hval
            simp only [validateTableCells] at hval
            by_cases hkb : tableKeyInBounds lo hi k = true
            · simp only [hkb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
              cases hc : validateTableGo g fuel vis lo (some k) cp with
              | none => simp [hc] at hval
              | some res1 =>
                  rcases res1 with ⟨cTree, cH, vis1⟩
                  simp only [hc] at hval
                  cases hr : validateTableCells g fuel vis1 (some k) hi rest right with
                  | none => simp [hr] at hval
                  | some res2 =>
                      rcases res2 with ⟨restCells, rT, rH, vis2⟩
                      simp only [hr] at hval
                      by_cases heq : cH = rH
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hval
                        rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                        subst heq
                        obtain ⟨hinvC, hrootC, hhC, hrangeC, hnodupC, hdisjC, hmemC, hmatchC⟩ :=
                          ih vis lo (some k) cp cTree cH vis1 hc
                        obtain ⟨hinvR, hhR, hmapR, hrootR, hrangeR, hnodupR, hdisjR, hmemR,
                                hcmR, hmatchR⟩ :=
                          ihRest right vis1 (some k) hi restCells rT cH vis2 hr
                        refine ⟨?_, hhR, ?_, hrootR, ?_, ?_, ?_, ?_, ?_, hmatchR⟩
                        · simp only [TableCellsInv]; exact ⟨hkb, hinvC, hinvR⟩
                        · simp [hrootC, hmapR]
                        · intro q hq
                          simp only [TableTree.cellsPages, List.append_assoc, List.mem_append] at hq
                          rcases hq with hq | hq
                          · exact hrangeC q hq
                          · exact hrangeR q (by simpa [List.mem_append] using hq)
                        · simp only [TableTree.cellsPages, List.append_assoc]
                          rw [List.nodup_append]
                          refine ⟨hnodupC, hnodupR, ?_⟩
                          intro a ha b hb hab
                          subst hab
                          exact hdisjR a hb ((hmemC a).mpr (Or.inl ha))
                        · intro q hq
                          simp only [TableTree.cellsPages, List.append_assoc, List.mem_append] at hq
                          rcases hq with hq | hq
                          · exact hdisjC q hq
                          · intro hqv
                            exact hdisjR q (by simpa [List.mem_append] using hq)
                              ((hmemC q).mpr (Or.inr hqv))
                        · intro q
                          rw [hmemR q, hmemC q]
                          simp only [TableTree.cellsPages, List.append_assoc, List.mem_append]
                          exact ⟨fun h => by rcases h with (h | h) | h | h <;> simp [h],
                                 fun h => by rcases h with (h | h | h) | h <;> simp [h]⟩
                        · exact ⟨hmatchC, hcmR⟩
                      · simp [heq] at hval
            · simp [hkb] at hval
      intro vis lo hi p t h vis' hval
      simp only [validateTableGo] at hval
      by_cases hbad : p = 0 ∨ p > g.pageCount ∨ p ∈ vis
      · simp [hbad] at hval
      · simp only [hbad, ↓reduceIte] at hval
        have hp1 : 1 ≤ p := by omega
        have hp2 : p ≤ g.pageCount := by omega
        have hpvis : p ∉ vis := fun hc => hbad (Or.inr (Or.inr hc))
        cases hget : g.get p with
        | none => simp [hget] at hval
        | some node =>
            cases node with
            | leafTable entries =>
                simp only [hget] at hval
                by_cases hlv : tableLeafEntriesValid lo hi entries = true
                · simp only [hlv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hval
                  rcases hval with ⟨rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
                  · simp only [TableTreeInv]; exact hlv
                  · intro q hq
                    simp [TableTree.pages] at hq
                    subst hq; exact ⟨hp1, hp2⟩
                  · simp [TableTree.pages]
                  · intro q hq
                    simp [TableTree.pages] at hq
                    subst hq; exact hpvis
                  · intro q
                    simp [TableTree.pages]
                  · exact ⟨hp1, hp2, hget⟩
                · simp [hlv] at hval
            | interiorTable cells right =>
                simp only [hget] at hval
                cases hcs : validateTableCells g fuel (p :: vis) lo hi cells right with
                | none => simp [hcs] at hval
                | some res =>
                    rcases res with ⟨builtCells, rTree, childH, v'⟩
                    simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hval
                    rcases hval with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hinv, hh, hmap, hroot, hrange, hnodup, hdisj, hmem, hcm, hmatch⟩ :=
                      ihCells cells right (p :: vis) lo hi builtCells rTree childH v' hcs
                    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · simp only [TableTreeInv]; exact hinv
                    · simp [TableTree.height, hh]
                    · intro q hq
                      simp only [TableTree.pages, List.cons_append, List.mem_cons] at hq
                      rcases hq with rfl | hq
                      · exact ⟨hp1, hp2⟩
                      · exact hrange q hq
                    · simp only [TableTree.pages, List.cons_append, List.nodup_cons]
                      refine ⟨?_, hnodup⟩
                      intro hpIn
                      exact hdisj p hpIn (List.mem_cons_self ..)
                    · intro q hq
                      simp only [TableTree.pages, List.cons_append, List.mem_cons] at hq
                      rcases hq with rfl | hq
                      · exact hpvis
                      · intro hqv
                        exact hdisj q hq (List.mem_cons_of_mem p hqv)
                    · intro q
                      rw [hmem q]
                      simp only [TableTree.pages, List.cons_append, List.mem_cons]
                      exact ⟨fun h => by rcases h with h | rfl | h <;> simp [*],
                             fun h => by rcases h with (rfl | h) | h <;> simp [*]⟩
                    · exact ⟨hp1, hp2, by rw [hget, hmap, hroot], hcm, hmatch⟩
            | leafIndex _ => simp [hget] at hval
            | interiorIndex _ _ => simp [hget] at hval

private theorem validateIndexGo_sound (g : PageGraph) :
    ∀ fuel vis lo hi p t h vis',
      validateIndexGo g fuel vis lo hi p = some (t, h, vis') →
      IndexTreeInv lo hi h t ∧
      t.rootPage = p ∧
      t.height = h ∧
      (∀ q ∈ t.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
      t.pages.Nodup ∧
      (∀ q ∈ t.pages, q ∉ vis) ∧
      (∀ q, q ∈ vis' ↔ q ∈ t.pages ∨ q ∈ vis) ∧
      IndexTreeMatchesGraph g t := by
  intro fuel
  induction fuel with
  | zero =>
      intro vis lo hi p t h vis' hval
      simp [validateIndexGo] at hval
  | succ fuel ih =>
      have ihCells : ∀ cells right vis lo hi builtCells rTree ch vis',
          validateIndexCells g fuel vis lo hi cells right =
            some (builtCells, rTree, ch, vis') →
          IndexCellsInv lo hi ch builtCells rTree ∧
          rTree.height = ch ∧
          builtCells.map (fun c => (c.1.rootPage, c.2)) = cells ∧
          rTree.rootPage = right ∧
          (∀ q ∈ IndexTree.cellsPages builtCells ++ rTree.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
          (IndexTree.cellsPages builtCells ++ rTree.pages).Nodup ∧
          (∀ q ∈ IndexTree.cellsPages builtCells ++ rTree.pages, q ∉ vis) ∧
          (∀ q, q ∈ vis' ↔ q ∈ IndexTree.cellsPages builtCells ++ rTree.pages ∨ q ∈ vis) ∧
          IndexCellsMatchGraph g builtCells ∧
          IndexTreeMatchesGraph g rTree := by
        intro cells
        induction cells with
        | nil =>
            intro right vis lo hi builtCells rTree ch vis' hval
            simp only [validateIndexCells] at hval
            cases hg : validateIndexGo g fuel vis lo hi right with
            | none => simp [hg] at hval
            | some res =>
                rcases res with ⟨rt, rh, v'⟩
                simp only [hg, Option.some.injEq, Prod.mk.injEq] at hval
                rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨hinv, hroot, hh, hrange, hnodup, hdisj, hmem, hmatch⟩ :=
                  ih vis lo hi right rt rh v' hg
                refine ⟨?_, hh, rfl, hroot, ?_, ?_, ?_, ?_, ?_, hmatch⟩
                · simpa [IndexCellsInv] using hinv
                · simpa [IndexTree.cellsPages] using hrange
                · simpa [IndexTree.cellsPages] using hnodup
                · simpa [IndexTree.cellsPages] using hdisj
                · simpa [IndexTree.cellsPages] using hmem
                · simp [IndexCellsMatchGraph]
        | cons hd rest ihRest =>
            rcases hd with ⟨cp, k⟩
            intro right vis lo hi builtCells rTree ch vis' hval
            simp only [validateIndexCells] at hval
            by_cases hkb : indexKeyInBounds lo hi k = true
            · simp only [hkb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
              cases hc : validateIndexGo g fuel vis lo (some k) cp with
              | none => simp [hc] at hval
              | some res1 =>
                  rcases res1 with ⟨cTree, cH, vis1⟩
                  simp only [hc] at hval
                  cases hr : validateIndexCells g fuel vis1 (some k) hi rest right with
                  | none => simp [hr] at hval
                  | some res2 =>
                      rcases res2 with ⟨restCells, rT, rH, vis2⟩
                      simp only [hr] at hval
                      by_cases heq : cH = rH
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hval
                        rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                        subst heq
                        obtain ⟨hinvC, hrootC, hhC, hrangeC, hnodupC, hdisjC, hmemC, hmatchC⟩ :=
                          ih vis lo (some k) cp cTree cH vis1 hc
                        obtain ⟨hinvR, hhR, hmapR, hrootR, hrangeR, hnodupR, hdisjR, hmemR,
                                hcmR, hmatchR⟩ :=
                          ihRest right vis1 (some k) hi restCells rT cH vis2 hr
                        refine ⟨?_, hhR, ?_, hrootR, ?_, ?_, ?_, ?_, ?_, hmatchR⟩
                        · simp only [IndexCellsInv]; exact ⟨hkb, hinvC, hinvR⟩
                        · simp [hrootC, hmapR]
                        · intro q hq
                          simp only [IndexTree.cellsPages, List.append_assoc, List.mem_append] at hq
                          rcases hq with hq | hq
                          · exact hrangeC q hq
                          · exact hrangeR q (by simpa [List.mem_append] using hq)
                        · simp only [IndexTree.cellsPages, List.append_assoc]
                          rw [List.nodup_append]
                          refine ⟨hnodupC, hnodupR, ?_⟩
                          intro a ha b hb hab
                          subst hab
                          exact hdisjR a hb ((hmemC a).mpr (Or.inl ha))
                        · intro q hq
                          simp only [IndexTree.cellsPages, List.append_assoc, List.mem_append] at hq
                          rcases hq with hq | hq
                          · exact hdisjC q hq
                          · intro hqv
                            exact hdisjR q (by simpa [List.mem_append] using hq)
                              ((hmemC q).mpr (Or.inr hqv))
                        · intro q
                          rw [hmemR q, hmemC q]
                          simp only [IndexTree.cellsPages, List.append_assoc, List.mem_append]
                          exact ⟨fun h => by rcases h with (h | h) | h | h <;> simp [h],
                                 fun h => by rcases h with (h | h | h) | h <;> simp [h]⟩
                        · exact ⟨hmatchC, hcmR⟩
                      · simp [heq] at hval
            · simp [hkb] at hval
      intro vis lo hi p t h vis' hval
      simp only [validateIndexGo] at hval
      by_cases hbad : p = 0 ∨ p > g.pageCount ∨ p ∈ vis
      · simp [hbad] at hval
      · simp only [hbad, ↓reduceIte] at hval
        have hp1 : 1 ≤ p := by omega
        have hp2 : p ≤ g.pageCount := by omega
        have hpvis : p ∉ vis := fun hc => hbad (Or.inr (Or.inr hc))
        cases hget : g.get p with
        | none => simp [hget] at hval
        | some node =>
            cases node with
            | leafIndex entries =>
                simp only [hget] at hval
                by_cases hlv : indexLeafEntriesValid lo hi entries = true
                · simp only [hlv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hval
                  rcases hval with ⟨rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
                  · simp only [IndexTreeInv]; exact hlv
                  · intro q hq
                    simp [IndexTree.pages] at hq
                    subst hq; exact ⟨hp1, hp2⟩
                  · simp [IndexTree.pages]
                  · intro q hq
                    simp [IndexTree.pages] at hq
                    subst hq; exact hpvis
                  · intro q
                    simp [IndexTree.pages]
                  · exact ⟨hp1, hp2, hget⟩
                · simp [hlv] at hval
            | interiorIndex cells right =>
                simp only [hget] at hval
                cases hcs : validateIndexCells g fuel (p :: vis) lo hi cells right with
                | none => simp [hcs] at hval
                | some res =>
                    rcases res with ⟨builtCells, rTree, childH, v'⟩
                    simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hval
                    rcases hval with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hinv, hh, hmap, hroot, hrange, hnodup, hdisj, hmem, hcm, hmatch⟩ :=
                      ihCells cells right (p :: vis) lo hi builtCells rTree childH v' hcs
                    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · simp only [IndexTreeInv]; exact hinv
                    · simp [IndexTree.height, hh]
                    · intro q hq
                      simp only [IndexTree.pages, List.cons_append, List.mem_cons] at hq
                      rcases hq with rfl | hq
                      · exact ⟨hp1, hp2⟩
                      · exact hrange q hq
                    · simp only [IndexTree.pages, List.cons_append, List.nodup_cons]
                      refine ⟨?_, hnodup⟩
                      intro hpIn
                      exact hdisj p hpIn (List.mem_cons_self ..)
                    · intro q hq
                      simp only [IndexTree.pages, List.cons_append, List.mem_cons] at hq
                      rcases hq with rfl | hq
                      · exact hpvis
                      · intro hqv
                        exact hdisj q hq (List.mem_cons_of_mem p hqv)
                    · intro q
                      rw [hmem q]
                      simp only [IndexTree.pages, List.cons_append, List.mem_cons]
                      exact ⟨fun h => by rcases h with h | rfl | h <;> simp [*],
                             fun h => by rcases h with (rfl | h) | h <;> simp [*]⟩
                    · exact ⟨hp1, hp2, by rw [hget, hmap, hroot], hcm, hmatch⟩
            | leafTable _ => simp [hget] at hval
            | interiorTable _ _ => simp [hget] at hval

/-- Soundness of `validateTree`: any accepted tree satisfies its structural/separator
    invariant, has distinct in-range pages, and embeds faithfully in `g`. -/
theorem validateTree_sound (g : PageGraph) (kind : TreeKind) (root fuel : Nat)
    (vt : ValidatedTree) (hval : validateTree g kind root fuel = some vt) :
    match vt with
    | .table t h =>
        TableTreeInv none none h t ∧
        t.rootPage = root ∧
        t.height = h ∧
        (∀ q ∈ t.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
        t.pages.Nodup ∧
        TableTreeMatchesGraph g t
    | .index t h =>
        IndexTreeInv none none h t ∧
        t.rootPage = root ∧
        t.height = h ∧
        (∀ q ∈ t.pages, 1 ≤ q ∧ q ≤ g.pageCount) ∧
        t.pages.Nodup ∧
        IndexTreeMatchesGraph g t := by
  cases kind with
  | table =>
      simp only [validateTree] at hval
      cases hg : validateTableGo g fuel [] none none root with
      | none => simp [hg] at hval
      | some res =>
          rcases res with ⟨t, h, vis'⟩
          simp only [hg, Option.some.injEq] at hval
          subst hval
          obtain ⟨hinv, hroot, hh, hrange, hnodup, _, _, hmatch⟩ :=
            validateTableGo_sound g fuel [] none none root t h vis' hg
          exact ⟨hinv, hroot, hh, hrange, hnodup, hmatch⟩
  | index =>
      simp only [validateTree] at hval
      cases hg : validateIndexGo g fuel [] none none root with
      | none => simp [hg] at hval
      | some res =>
          rcases res with ⟨t, h, vis'⟩
          simp only [hg, Option.some.injEq] at hval
          subst hval
          obtain ⟨hinv, hroot, hh, hrange, hnodup, _, _, hmatch⟩ :=
            validateIndexGo_sound g fuel [] none none root t h vis' hg
          exact ⟨hinv, hroot, hh, hrange, hnodup, hmatch⟩

end VSqlite.Proofs.BTree
