/-
  Kernel-checked Lean 4 proofs for SQLite3 B-tree slotted-page cell allocation
  (`Proofs.BTree.PageAlloc`).
  Proves **Theorem 4 (`allocCell_preserves_inv`)**.
-/
import Specs.BTree.Page
import Proofs.BTree.PageBuf
import Proofs.BTree.PageDefrag

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### `insertAt`, `PairwiseDisjoint`, and `allocFromFreeblocks` Helpers -/

theorem insertAt_length {α : Type} (xs : List α) (idx : Nat) (x : α) (h : idx ≤ xs.length) :
    (insertAt xs idx x).length = xs.length + 1 := by
  unfold insertAt
  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
  omega

theorem insertAt_map {α β : Type} (f : α → β) (xs : List α) (idx : Nat) (x : α) :
    (insertAt xs idx x).map f = insertAt (xs.map f) idx (f x) := by
  unfold insertAt
  simp [List.map_take, List.map_drop]

theorem mem_insertAt {α : Type} {xs : List α} {idx : Nat} {x y : α} :
    y ∈ insertAt xs idx x ↔ y = x ∨ y ∈ xs := by
  unfold insertAt
  constructor
  · intro h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h1 | rfl) | h2
    · exact Or.inr (List.mem_of_mem_take h1)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h2)
  · intro h
    simp only [List.mem_append, List.mem_singleton]
    rcases h with rfl | hm
    · exact Or.inl (Or.inr rfl)
    · have hsplit : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
      rw [hsplit, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2

theorem pairwiseDisjoint_append_iff {xs ys : List (Nat × Nat)} :
    PairwiseDisjoint (xs ++ ys) ↔
      PairwiseDisjoint xs ∧ PairwiseDisjoint ys ∧
      ∀ a ∈ xs, ∀ b ∈ ys, IntervalsDisjoint a.1 a.2 b.1 b.2 := by
  induction xs with
  | nil => simp [PairwiseDisjoint]
  | cons hd tl ih =>
      simp only [List.cons_append, PairwiseDisjoint, List.mem_append, List.mem_cons, ih]
      constructor
      · rintro ⟨hhd, htl, hys, hcross⟩
        refine ⟨⟨fun p hp => hhd p (Or.inl hp), htl⟩, hys, ?_⟩
        intro a ha b hb
        rcases ha with rfl | hm
        · exact hhd b (Or.inr hb)
        · exact hcross a hm b hb
      · rintro ⟨⟨hhd, htl⟩, hys, hcross⟩
        refine ⟨?_, htl, hys, fun a ha b hb => hcross a (Or.inr ha) b hb⟩
        intro p hp
        rcases hp with h1 | h2
        · exact hhd p h1
        · exact hcross hd (Or.inl rfl) p h2

theorem pairwiseDisjoint_insertAt {xs : List (Nat × Nat)} {idx : Nat} {e : Nat × Nat}
    (hpd : PairwiseDisjoint xs)
    (he : ∀ p ∈ xs, IntervalsDisjoint e.1 e.2 p.1 p.2) :
    PairwiseDisjoint (insertAt xs idx e) := by
  unfold insertAt
  have hsplit : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
  rw [hsplit] at hpd
  rcases pairwiseDisjoint_append_iff.mp hpd with ⟨htake, hdrop, hcross⟩
  rw [List.append_assoc]
  apply pairwiseDisjoint_append_iff.mpr
  refine ⟨htake, ?_, ?_⟩
  · simp only [List.singleton_append, PairwiseDisjoint]
    exact ⟨fun p hp => he p (List.mem_of_mem_drop hp), hdrop⟩
  · intro a ha b hb
    simp only [List.singleton_append, List.mem_cons] at hb
    rcases hb with rfl | hbd
    · exact intervalsDisjoint_symm (he a (List.mem_of_mem_take ha))
    · exact hcross a ha b hbd

theorem freeblockChainOrdered_pairwiseDisjoint :
    ∀ (fbs : List Freeblock),
      (∀ fb ∈ fbs, minFreeblockSize ≤ fb.size) →
      FreeblockChainOrdered fbs →
      PairwiseDisjoint (fbs.map (fun fb => (fb.offset, fb.size)))
  | [], _, _ => trivial
  | [_], _, _ => by simp [PairwiseDisjoint]
  | fb1 :: fb2 :: rest, hsz, ⟨hstep, hordRest⟩ => by
      change (∀ p ∈ (fb2 :: rest).map (fun fb => (fb.offset, fb.size)),
                IntervalsDisjoint fb1.offset fb1.size p.1 p.2) ∧
             PairwiseDisjoint ((fb2 :: rest).map (fun fb => (fb.offset, fb.size)))
      refine ⟨?_, freeblockChainOrdered_pairwiseDisjoint (fb2 :: rest)
        (fun fb hfb => hsz fb (by simp [hfb])) hordRest⟩
      intro p hp
      rcases List.mem_map.mp hp with ⟨fb, hfb, rfl⟩
      have hge := freeblock_chain_ge_head (fb2 :: rest) fb2.offset hordRest
        (fun y hy => hsz y (by simp [hy]))
        (fun y _ heq => by injection heq with hy _; subst hy; exact Nat.le_refl _) fb hfb
      exact Or.inl (by omega)

/-- Soundness of `allocFromFreeblocks`: produces an in-bounds cell offset inside one of the
    original freeblocks, disjoint from all remaining freeblocks, and preserves freeblock
    validity and ordering. -/
theorem allocFromFreeblocks_sound (cellLen contentStart usable : Nat) (hpos : 0 < cellLen) :
    ∀ (fbs : List Freeblock) (frag : UInt8) (off : Nat) (newFbs : List Freeblock) (newFrag : UInt8),
      allocFromFreeblocks cellLen frag fbs = some (off, newFbs, newFrag) →
      (∀ fb ∈ fbs, minFreeblockSize ≤ fb.size ∧ contentStart ≤ fb.offset ∧ fb.offset + fb.size ≤ usable) →
      FreeblockChainOrdered fbs →
      (contentStart ≤ off ∧ off + cellLen ≤ usable) ∧
      (∃ fb ∈ fbs, fb.offset ≤ off ∧ off + cellLen ≤ fb.offset + fb.size) ∧
      (∀ fb' ∈ newFbs,
        minFreeblockSize ≤ fb'.size ∧ contentStart ≤ fb'.offset ∧ fb'.offset + fb'.size ≤ usable ∧
        IntervalsDisjoint off cellLen fb'.offset fb'.size ∧
        ∃ fb ∈ fbs, fb.offset ≤ fb'.offset ∧ fb'.offset + fb'.size ≤ fb.offset + fb.size) ∧
      FreeblockChainOrdered newFbs ∧
      (∀ lb, (∀ fb ∈ fbs, lb ≤ fb.offset) → ∀ fb' ∈ newFbs, lb ≤ fb'.offset) := by
  intro fbs
  induction fbs with
  | nil => intro _ _ _ _ h; simp [allocFromFreeblocks] at h
  | cons fb rest ih =>
      intro frag off newFbs newFrag h hval hord
      have ⟨hsz, hlo, hhi⟩ := hval fb (by simp)
      have hordRest : FreeblockChainOrdered rest := by
        cases rest with | nil => trivial | cons _ _ => exact hord.2
      have hrestGe : ∀ r ∈ rest, fb.offset + fb.size ≤ r.offset := by
        intro r hr
        cases rest with
        | nil => simp at hr
        | cons fb2 tl =>
            have hge := freeblock_chain_ge_head (fb2 :: tl) fb2.offset hord.2
              (fun y hy => (hval y (by simp [hy])).1)
              (fun y _ heq => by injection heq with hy _; subst hy; exact Nat.le_refl _) r hr
            have := hord.1; omega
      unfold allocFromFreeblocks at h
      by_cases hfit : cellLen ≤ fb.size
      · simp only [hfit, ite_true] at h
        by_cases hrem0 : fb.size - cellLen = 0
        · simp only [hrem0, beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨⟨hlo, by omega⟩, ⟨fb, by simp, Nat.le_refl _, by omega⟩, ?_, hordRest, ?_⟩
          · intro fb' hfb'
            have ⟨hs', hl', hh'⟩ := hval fb' (by simp [hfb'])
            have hge' := hrestGe fb' hfb'
            exact ⟨hs', hl', hh', Or.inl (by omega), ⟨fb', by simp [hfb'], Nat.le_refl _, Nat.le_refl _⟩⟩
          · intro lb hlb fb' hfb'; exact hlb fb' (by simp [hfb'])
        · have hrem0b : (fb.size - cellLen == 0) = false := beq_false_of_ne hrem0
          simp only [hrem0b, Bool.false_eq_true, ite_false] at h
          by_cases hrem4 : minFreeblockSize ≤ fb.size - cellLen
          · simp only [hrem4, ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            refine ⟨⟨by omega, by omega⟩, ⟨fb, by simp, by omega, by omega⟩, ?_, ?_, ?_⟩
            · intro fb' hfb'
              simp only [List.mem_cons] at hfb'
              rcases hfb' with rfl | hmem
              · exact ⟨hrem4, hlo, by dsimp only; omega, Or.inr (by dsimp only; omega),
                       ⟨fb, by simp, Nat.le_refl _, by dsimp only; omega⟩⟩
              · have ⟨hs', hl', hh'⟩ := hval fb' (by simp [hmem])
                have hge' := hrestGe fb' hmem
                exact ⟨hs', hl', hh', Or.inl (by omega), ⟨fb', by simp [hmem], Nat.le_refl _, Nat.le_refl _⟩⟩
            · cases rest with
              | nil => trivial
              | cons fb2 tl => exact ⟨by have := hord.1; dsimp only; omega, hord.2⟩
            · intro lb hlb fb' hfb'
              simp only [List.mem_cons] at hfb'
              rcases hfb' with rfl | hmem
              · exact hlb fb (by simp)
              · exact hlb fb' (by simp [hmem])
          · simp only [hrem4, ite_false] at h
            by_cases hfrag : frag.toNat + (fb.size - cellLen) ≤ maxFragmentedFreeBytes
            · simp only [hfrag, ite_true, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨⟨by omega, by omega⟩, ⟨fb, by simp, by omega, by omega⟩, ?_, hordRest, ?_⟩
              · intro fb' hfb'
                have ⟨hs', hl', hh'⟩ := hval fb' (by simp [hfb'])
                have hge' := hrestGe fb' hfb'
                exact ⟨hs', hl', hh', Or.inl (by omega), ⟨fb', by simp [hfb'], Nat.le_refl _, Nat.le_refl _⟩⟩
              · intro lb hlb fb' hfb'; exact hlb fb' (by simp [hfb'])
            · simp only [hfrag, ite_false] at h
              cases hrec : allocFromFreeblocks cellLen frag rest with
              | none => simp [hrec] at h
              | some res =>
                  rcases res with ⟨off', rest', frag'⟩
                  simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  have ⟨hbounds, ⟨fb0, hfb0, hfb0Lo, hfb0Hi⟩, hnewVal, hnewOrd, hlbPres⟩ :=
                    ih frag off' rest' frag' hrec (fun x hx => hval x (by simp [hx])) hordRest
                  have hfbGe := hrestGe fb0 hfb0
                  refine ⟨hbounds, ⟨fb0, by simp [hfb0], hfb0Lo, hfb0Hi⟩, ?_, ?_, ?_⟩
                  · intro fb' hfb'
                    simp only [List.mem_cons] at hfb'
                    rcases hfb' with hEq | hmem
                    · subst hEq
                      exact ⟨hsz, hlo, hhi, Or.inr (by omega), ⟨fb', by simp, Nat.le_refl _, Nat.le_refl _⟩⟩
                    · have ⟨hs', hl', hh', hd', ⟨orig, horig, ho1, ho2⟩⟩ := hnewVal fb' hmem
                      exact ⟨hs', hl', hh', hd', ⟨orig, by simp [horig], ho1, ho2⟩⟩
                  · cases rest' with
                    | nil => trivial
                    | cons fb2' tl' =>
                        have hge2 := hlbPres (fb.offset + fb.size) hrestGe fb2' (by simp)
                        exact ⟨hge2, hnewOrd⟩
                  · intro lb hlb fb' hfb'
                    simp only [List.mem_cons] at hfb'
                    rcases hfb' with hEq | hmem
                    · subst hEq; exact hlb fb' (by simp)
                    · exact hlbPres lb (fun x hx => hlb x (by simp [hx])) fb' hmem
      · simp only [hfit, ite_false] at h
        cases hrec : allocFromFreeblocks cellLen frag rest with
        | none => simp [hrec] at h
        | some res =>
            rcases res with ⟨off', rest', frag'⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ⟨hbounds, ⟨fb0, hfb0, hfb0Lo, hfb0Hi⟩, hnewVal, hnewOrd, hlbPres⟩ :=
              ih frag off' rest' frag' hrec (fun x hx => hval x (by simp [hx])) hordRest
            have hfbGe := hrestGe fb0 hfb0
            refine ⟨hbounds, ⟨fb0, by simp [hfb0], hfb0Lo, hfb0Hi⟩, ?_, ?_, ?_⟩
            · intro fb' hfb'
              simp only [List.mem_cons] at hfb'
              rcases hfb' with hEq | hmem
              · subst hEq
                exact ⟨hsz, hlo, hhi, Or.inr (by omega), ⟨fb', by simp, Nat.le_refl _, Nat.le_refl _⟩⟩
              · have ⟨hs', hl', hh', hd', ⟨orig, horig, ho1, ho2⟩⟩ := hnewVal fb' hmem
                exact ⟨hs', hl', hh', hd', ⟨orig, by simp [horig], ho1, ho2⟩⟩
            · cases rest' with
              | nil => trivial
              | cons fb2' tl' =>
                  have hge2 := hlbPres (fb.offset + fb.size) hrestGe fb2' (by simp)
                  exact ⟨hge2, hnewOrd⟩
            · intro lb hlb fb' hfb'
              simp only [List.mem_cons] at hfb'
              rcases hfb' with hEq | hmem
              · subst hEq; exact hlb fb' (by simp)
              · exact hlbPres lb (fun x hx => hlb x (by simp [hx])) fb' hmem

/-! ### Theorem 4: `allocCell_preserves_inv` -/

theorem cellLen_pos_of_isValid {kind : PageKind} {u : Nat} {cell : List UInt8}
    (h : isValidCellBytes kind u cell = true) : 0 < cell.length := by
  unfold isValidCellBytes at h
  cases hp : parseCell kind u cell with
  | error _ => simp [hp] at h
  | ok res =>
      simp only [hp, decide_eq_true_eq] at h
      exact h.1

/-- **Theorem 4 (`allocCell_preserves_inv`)**: Allocating and inserting a cell into a valid
    slotted page preserves `PageInv` and updates `cellSeq` via `insertAt`. -/
theorem allocCell_preserves_inv (p : Page) (idx : Nat) (cell : List UInt8) (p' : Page)
    (hinv : PageInv p) (halloc : allocCell p idx cell = some p') :
    PageInv p' ∧ cellSeq p' = insertAt (cellSeq p) idx cell := by
  unfold allocCell at halloc
  split at halloc
  · simp at halloc
  · rename_i hguard
    have hidxLe : idx ≤ p.cells.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hguard; omega
    have hcellVal : isValidCellBytes p.kind p.cfg.usableSize cell = true := by
      cases hv : isValidCellBytes p.kind p.cfg.usableSize cell <;> simp_all
    have hcellPos : 0 < cell.length := cellLen_pos_of_isValid hcellVal
    have hcellSeqEq : ∀ (cs : List CellSlot) (off : Nat),
        (insertAt cs idx { offset := off, data := cell }).map (·.data) =
          insertAt (cs.map (·.data)) idx cell := by
      intro cs off; exact insertAt_map (·.data) cs idx { offset := off, data := cell }
    have hccPd : PairwiseDisjoint (p.cells.map (fun c => (c.offset, c.data.length))) :=
      pairwiseDisjoint_append_left hinv.extentsDisjoint
    have hcfCross := pairwiseDisjoint_cross hinv.extentsDisjoint
    cases hfbAlloc : (if p.headerAndPointerEnd + 2 ≤ p.cellContentStart then
                        allocFromFreeblocks cell.length p.fragmentedFreeBytes p.freeblocks
                      else none) with
    | some res =>
        rcases res with ⟨off, newFbs, newFrag⟩
        simp only [hfbAlloc, Option.some.injEq] at halloc
        subst halloc
        have hhdrRoom : p.headerAndPointerEnd + 2 ≤ p.cellContentStart := by
          by_cases h : p.headerAndPointerEnd + 2 ≤ p.cellContentStart
          · exact h
          · simp [h] at hfbAlloc
        simp only [hhdrRoom, ite_true] at hfbAlloc
        have ⟨⟨hoffLo, hoffHi⟩, ⟨fb0, hfb0, hfb0Lo, hfb0Hi⟩, hnewFbVal, hnewFbOrd, _⟩ :=
          allocFromFreeblocks_sound cell.length p.cellContentStart p.cfg.usableSize hcellPos
            p.freeblocks p.fragmentedFreeBytes off newFbs newFrag hfbAlloc
            hinv.freeblocksValid hinv.freeblocksOrdered
        refine ⟨?_, hcellSeqEq p.cells off⟩
        exact {
          cfgValid := hinv.cfgValid
          rmcMatchesKind := hinv.rmcMatchesKind
          pageOneHeaderLen := hinv.pageOneHeaderLen
          reservedTrailerLen := hinv.reservedTrailerLen
          headerBeforeContent := by
            unfold Page.headerAndPointerEnd at hhdrRoom ⊢
            dsimp only
            simp only [insertAt_length p.cells idx _ hidxLe]; omega
          contentWithinUsable := hinv.contentWithinUsable
          cellsValid := by
            intro c hc
            rcases mem_insertAt.mp hc with rfl | hm
            · exact ⟨hcellPos, hoffLo, hoffHi, hcellVal⟩
            · exact hinv.cellsValid c hm
          freeblocksValid := fun fb hfb =>
            let ⟨hs, hl, hh, _, _⟩ := hnewFbVal fb hfb; ⟨hs, hl, hh⟩
          freeblocksOrdered := hnewFbOrd
          extentsDisjoint := by
            unfold Page.allExtents
            dsimp only
            simp only [insertAt_map]
            apply pairwiseDisjoint_append_iff.mpr
            refine ⟨?_, ?_, ?_⟩
            · apply pairwiseDisjoint_insertAt hccPd
              intro ext hext
              rcases List.mem_map.mp hext with ⟨c, hc, rfl⟩
              have hd := hcfCross (c.offset, c.data.length) (List.mem_map_of_mem hc)
                (fb0.offset, fb0.size) (List.mem_map_of_mem hfb0)
              unfold IntervalsDisjoint at hd ⊢; omega
            · exact freeblockChainOrdered_pairwiseDisjoint newFbs
                (fun fb hfb => (hnewFbVal fb hfb).1) hnewFbOrd
            · intro a ha b hb
              rcases List.mem_map.mp hb with ⟨fb', hfb', rfl⟩
              rcases mem_insertAt.mp ha with rfl | ham
              · exact (hnewFbVal fb' hfb').2.2.2.1
              · rcases List.mem_map.mp ham with ⟨c, hc, rfl⟩
                have ⟨_, _, _, _, ⟨orig, horig, ho1, ho2⟩⟩ := hnewFbVal fb' hfb'
                have hd := hcfCross (c.offset, c.data.length) (List.mem_map_of_mem hc)
                  (orig.offset, orig.size) (List.mem_map_of_mem horig)
                unfold IntervalsDisjoint at hd ⊢; omega
        }
    | none =>
        simp only [hfbAlloc] at halloc
        by_cases hbump : p.headerAndPointerEnd + 2 + cell.length ≤ p.cellContentStart
        · simp only [hbump, ite_true, Option.some.injEq] at halloc
          subst halloc
          refine ⟨?_, hcellSeqEq p.cells (p.cellContentStart - cell.length)⟩
          exact {
            cfgValid := hinv.cfgValid
            rmcMatchesKind := hinv.rmcMatchesKind
            pageOneHeaderLen := hinv.pageOneHeaderLen
            reservedTrailerLen := hinv.reservedTrailerLen
            headerBeforeContent := by
              unfold Page.headerAndPointerEnd at hbump ⊢
              dsimp only
              simp only [insertAt_length p.cells idx _ hidxLe]; omega
            contentWithinUsable := by dsimp only; have := hinv.contentWithinUsable; omega
            cellsValid := by
              intro c hc
              rcases mem_insertAt.mp hc with rfl | hm
              · exact ⟨hcellPos, Nat.le_refl _, by dsimp only; have := hinv.contentWithinUsable; omega, hcellVal⟩
              · have ⟨hp, hlo, hhi, hv⟩ := hinv.cellsValid c hm
                exact ⟨hp, by dsimp only; omega, hhi, hv⟩
            freeblocksValid := fun fb hfb =>
              let ⟨hs, hl, hh⟩ := hinv.freeblocksValid fb hfb; ⟨hs, by dsimp only; omega, hh⟩
            freeblocksOrdered := hinv.freeblocksOrdered
            extentsDisjoint := by
              unfold Page.allExtents
              dsimp only
              simp only [insertAt_map]
              apply pairwiseDisjoint_append_iff.mpr
              refine ⟨?_, ?_, ?_⟩
              · apply pairwiseDisjoint_insertAt hccPd
                intro ext hext
                rcases List.mem_map.mp hext with ⟨c, hc, rfl⟩
                have hlo := (hinv.cellsValid c hc).2.1
                exact Or.inl (by omega)
              · exact freeblockChainOrdered_pairwiseDisjoint p.freeblocks
                  (fun fb hfb => (hinv.freeblocksValid fb hfb).1) hinv.freeblocksOrdered
              · intro a ha b hb
                rcases List.mem_map.mp hb with ⟨fb, hfb, rfl⟩
                rcases mem_insertAt.mp ha with rfl | ham
                · have hlo := (hinv.freeblocksValid fb hfb).2.1
                  exact Or.inl (by omega)
                · exact hcfCross a ham (fb.offset, fb.size) (List.mem_map_of_mem hfb)
          }
        · simp only [hbump, ite_false] at halloc
          have ⟨hpdInv, hpdSeq, hpdFbs, _⟩ := defrag_preserves_cells p hinv
          have hpdLen : (defrag p).cells.length = p.cells.length := by
            have := congrArg List.length hpdSeq
            simpa [cellSeq] using this
          by_cases hdbump : p.headerAndPointerEnd + 2 + cell.length ≤ (defrag p).cellContentStart
          · simp only [hdbump, ite_true, Option.some.injEq] at halloc
            subst halloc
            refine ⟨?_, ?_⟩
            · exact {
                cfgValid := hpdInv.cfgValid
                rmcMatchesKind := hpdInv.rmcMatchesKind
                pageOneHeaderLen := hpdInv.pageOneHeaderLen
                reservedTrailerLen := hpdInv.reservedTrailerLen
                headerBeforeContent := by
                  unfold Page.headerAndPointerEnd at hdbump ⊢
                  dsimp only
                  have hkind : (defrag p).kind = p.kind := rfl
                  have hcfg : (defrag p).cfg = p.cfg := rfl
                  simp only [hkind, hcfg, insertAt_length (defrag p).cells idx _ (by omega), hpdLen]
                  omega
                contentWithinUsable := by dsimp only; have := hpdInv.contentWithinUsable; omega
                cellsValid := by
                  intro c hc
                  rcases mem_insertAt.mp hc with rfl | hm
                  · exact ⟨hcellPos, Nat.le_refl _, by dsimp only; have := hpdInv.contentWithinUsable; omega, hcellVal⟩
                  · have ⟨hp, hlo, hhi, hv⟩ := hpdInv.cellsValid c hm
                    exact ⟨hp, by dsimp only; omega, hhi, hv⟩
                freeblocksValid := by simp [hpdFbs]
                freeblocksOrdered := by simp [hpdFbs]; trivial
                extentsDisjoint := by
                  unfold Page.allExtents
                  dsimp only
                  simp only [hpdFbs, List.map_nil, List.append_nil, insertAt_map]
                  have hpdCellsPd : PairwiseDisjoint ((defrag p).cells.map (fun c => (c.offset, c.data.length))) :=
                    pairwiseDisjoint_append_left hpdInv.extentsDisjoint
                  apply pairwiseDisjoint_insertAt hpdCellsPd
                  intro ext hext
                  rcases List.mem_map.mp hext with ⟨c, hc, rfl⟩
                  have hlo := (hpdInv.cellsValid c hc).2.1
                  exact Or.inl (by omega)
              }
            · unfold cellSeq at hpdSeq ⊢
              rw [hcellSeqEq (defrag p).cells ((defrag p).cellContentStart - cell.length), hpdSeq]
          · simp [hdbump] at halloc

end VSqlite.Proofs.BTree
