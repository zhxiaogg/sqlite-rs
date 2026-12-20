/-
  Kernel-checked Lean 4 proofs for SQLite3 B-tree slotted-page defragmentation
  (`Proofs.BTree.PageDefrag`).
  Proves **Theorem 5 (`defrag_preserves_cells`)**.
-/
import Specs.BTree.Page
import Proofs.BTree.PageBuf

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Sum of Lengths of Pairwise-Disjoint Positive Intervals -/

/-- Sum of lengths of a list of `(start, len)` intervals. -/
def sumIntervals : List (Nat × Nat) → Nat
  | [] => 0
  | (_, l) :: rest => l + sumIntervals rest

/-- Extracts an interval with minimum start offset from a non-empty list,
    returning `(minInterval, remainingIntervals)`. -/
def extractMinStart : (xs : List (Nat × Nat)) → xs ≠ [] → (Nat × Nat) × List (Nat × Nat)
  | [x], _ => (x, [])
  | x :: y :: rest, _ =>
      let (m, rem) := extractMinStart (y :: rest) (by simp)
      if x.1 ≤ m.1 then (x, y :: rest) else (m, x :: rem)

theorem extractMinStart_spec :
    ∀ (xs : List (Nat × Nat)) (hne : xs ≠ []),
      let (m, rem) := extractMinStart xs hne
      rem.length + 1 = xs.length ∧
      m ∈ xs ∧
      (∀ z ∈ rem, z ∈ xs) ∧
      (∀ w ∈ xs, m.1 ≤ w.1) ∧
      sumIntervals xs = m.2 + sumIntervals rem ∧
      (PairwiseDisjoint xs →
        (∀ z ∈ rem, IntervalsDisjoint m.1 m.2 z.1 z.2) ∧ PairwiseDisjoint rem) := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x tail ih =>
      intro _
      cases tail with
      | nil =>
          refine ⟨by simp, by simp, by simp, by simp, by simp [sumIntervals], ?_⟩
          intro _; exact ⟨by simp, trivial⟩
      | cons y rest =>
          have hih := ih (by simp)
          unfold extractMinStart
          rcases hsplit : extractMinStart (y :: rest) (by simp) with ⟨m, rem⟩
          rw [hsplit] at hih
          rcases hih with ⟨hlen, hmMem, hremSub, hxsMin, hsum, hdisj⟩
          by_cases hle : x.1 ≤ m.1
          · simp only [hle, ite_true]
            refine ⟨by simp, by simp, fun z hz => by simp [hz], ?_, by simp [sumIntervals], ?_⟩
            · intro w hw
              rw [List.mem_cons] at hw
              rcases hw with rfl | hwt
              · exact Nat.le_refl _
              · exact Nat.le_trans hle (hxsMin w hwt)
            · intro hpd
              simp only [PairwiseDisjoint] at hpd
              exact hpd
          · simp only [hle, ite_false]
            refine ⟨by simp [hlen], by simp [hmMem], ?_, ?_, ?_, ?_⟩
            · intro z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hzr
              · simp
              · exact List.mem_cons_of_mem x (hremSub z hzr)
            · intro w hw
              rw [List.mem_cons] at hw
              rcases hw with rfl | hwt
              · omega
              · exact hxsMin w hwt
            · change x.2 + sumIntervals (y :: rest) = m.2 + (x.2 + sumIntervals rem)
              omega
            · intro hpd
              simp only [PairwiseDisjoint] at hpd
              rcases hpd with ⟨hxTail, hpdTail⟩
              rcases hdisj hpdTail with ⟨hmDisjRem, hpdRem⟩
              refine ⟨?_, ?_⟩
              · intro z hz
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hzr
                · exact intervalsDisjoint_symm (hxTail m hmMem)
                · exact hmDisjRem z hzr
              · exact ⟨fun z hz => hxTail z (hremSub z hz), hpdRem⟩

/-- Key packing bound: pairwise-disjoint positive-length intervals within `[lo, hi)`
    have total length at most `hi - lo`. -/
theorem disjoint_intervals_sum_le :
    ∀ (n : Nat) (xs : List (Nat × Nat)) (lo hi : Nat),
      xs.length = n →
      PairwiseDisjoint xs →
      (∀ p ∈ xs, 0 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi) →
      sumIntervals xs ≤ hi - lo := by
  intro n
  induction n with
  | zero =>
      intro xs lo hi hlen _ _
      cases xs with
      | nil => simp [sumIntervals]
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro xs lo hi hlen hpd hbounds
      have hne : xs ≠ [] := by intro h; subst h; simp at hlen
      have hspec := extractMinStart_spec xs hne
      rcases hsplit : extractMinStart xs hne with ⟨m, rem⟩
      rw [hsplit] at hspec
      rcases hspec with ⟨hremLen, hmMem, hremSub, hxsMin, hsum, hdisj⟩
      rcases hdisj hpd with ⟨hmDisjRem, hpdRem⟩
      have ⟨hmPos, hmLo, hmHi⟩ := hbounds m hmMem
      have hremBounds : ∀ z ∈ rem, 0 < z.2 ∧ m.1 + m.2 ≤ z.1 ∧ z.1 + z.2 ≤ hi := by
        intro z hz
        have ⟨hzPos, _, hzHi⟩ := hbounds z (hremSub z hz)
        have hmLeZ : m.1 ≤ z.1 := hxsMin z (hremSub z hz)
        have hd : IntervalsDisjoint m.1 m.2 z.1 z.2 := hmDisjRem z hz
        unfold IntervalsDisjoint at hd
        exact ⟨hzPos, by omega, hzHi⟩
      have hremSum := ih rem (m.1 + m.2) hi (by omega) hpdRem hremBounds
      rw [hsum]
      omega

/-! ### `packCells` & Theorem 5 (`defrag_preserves_cells`) -/

theorem packCells_spec (kind : PageKind) (usable : Nat) :
    ∀ (cells : List CellSlot) (cursor : Nat),
      sumIntervals (cells.map (fun c => (c.offset, c.data.length))) ≤ cursor →
      (∀ c ∈ cells, 0 < c.data.length ∧ isValidCellBytes kind usable c.data = true) →
      let (packed, finalStart) := packCells cursor cells
      packed.map (·.data) = cells.map (·.data) ∧
      packed.length = cells.length ∧
      finalStart + sumIntervals (cells.map (fun c => (c.offset, c.data.length))) = cursor ∧
      (∀ c ∈ packed,
        0 < c.data.length ∧
        finalStart ≤ c.offset ∧
        c.offset + c.data.length ≤ cursor ∧
        isValidCellBytes kind usable c.data = true) ∧
      PairwiseDisjoint (packed.map (fun c => (c.offset, c.data.length))) := by
  intro cells
  induction cells with
  | nil =>
      intro cursor _ _
      refine ⟨rfl, rfl, by simp [sumIntervals], by simp, trivial⟩
  | cons c rest ih =>
      intro cursor hsum hval
      simp only [List.map_cons, sumIntervals] at hsum ⊢
      have ⟨hcPos, hcVal⟩ := hval c (by simp)
      have hrestSum : sumIntervals (rest.map (fun c => (c.offset, c.data.length))) ≤ cursor - c.data.length := by
        omega
      have hih := ih (cursor - c.data.length) hrestSum (fun c' hc' => hval c' (by simp [hc']))
      unfold packCells
      dsimp only
      rcases hpk : packCells (cursor - c.data.length) rest with ⟨packedRest, finalStart⟩
      rw [hpk] at hih
      dsimp only at hih ⊢
      rcases hih with ⟨hmap, hlen, hfinal, hrestVal, hrestPd⟩
      refine ⟨by simp [hmap], by simp [hlen], by omega, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨hcPos, by dsimp only; omega, by dsimp only; omega, hcVal⟩
        · have ⟨hp, hlo, hhi, hv⟩ := hrestVal x hmem
          exact ⟨hp, hlo, by omega, hv⟩
      · simp only [List.map_cons, PairwiseDisjoint]
        refine ⟨?_, hrestPd⟩
        intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have ⟨_, _, hhi, _⟩ := hrestVal x hx
        exact Or.inr hhi

/-- **Theorem 5 (`defrag_preserves_cells`)**: Defragmenting a valid slotted page preserves
    `PageInv` and the logical cell sequence `cellSeq`, while eliminating all freeblocks
    and fragmented free bytes. -/
theorem defrag_preserves_cells (p : Page) (hinv : PageInv p) :
    PageInv (defrag p) ∧
    cellSeq (defrag p) = cellSeq p ∧
    (defrag p).freeblocks = [] ∧
    (defrag p).fragmentedFreeBytes = 0 := by
  have hccPd : PairwiseDisjoint (p.cells.map (fun c => (c.offset, c.data.length))) :=
    pairwiseDisjoint_append_left hinv.extentsDisjoint
  have hsumBound :
      sumIntervals (p.cells.map (fun c => (c.offset, c.data.length))) ≤
        p.cfg.usableSize - p.cellContentStart := by
    apply disjoint_intervals_sum_le (p.cells.length) _ p.cellContentStart p.cfg.usableSize
      (by simp) hccPd
    intro ext hext
    rcases List.mem_map.mp hext with ⟨c, hc, rfl⟩
    have ⟨hpos, hlo, hhi, _⟩ := hinv.cellsValid c hc
    exact ⟨hpos, hlo, hhi⟩
  have hspec := packCells_spec p.kind p.cfg.usableSize p.cells p.cfg.usableSize
    (by have := hinv.contentWithinUsable; omega)
    (fun c hc => ⟨(hinv.cellsValid c hc).1, (hinv.cellsValid c hc).2.2.2⟩)
  unfold defrag cellSeq
  rcases hpk : packCells p.cfg.usableSize p.cells with ⟨packed, finalStart⟩
  rw [hpk] at hspec
  dsimp only at hspec ⊢
  rcases hspec with ⟨hmap, hlen, hfinal, hpackedVal, hpackedPd⟩
  have hhdrLe : p.headerAndPointerEnd ≤ p.cellContentStart := hinv.headerBeforeContent
  have hcsLe : p.cellContentStart ≤ p.cfg.usableSize := hinv.contentWithinUsable
  refine ⟨?_, hmap, rfl, rfl⟩
  exact {
    cfgValid := hinv.cfgValid
    rmcMatchesKind := hinv.rmcMatchesKind
    pageOneHeaderLen := hinv.pageOneHeaderLen
    reservedTrailerLen := hinv.reservedTrailerLen
    headerBeforeContent := by
      unfold Page.headerAndPointerEnd at hhdrLe ⊢
      dsimp only
      simp only [hlen]
      omega
    contentWithinUsable := by dsimp only; omega
    cellsValid := hpackedVal
    freeblocksValid := by simp
    freeblocksOrdered := trivial
    extentsDisjoint := by
      unfold Page.allExtents
      simpa using hpackedPd
  }

end VSqlite.Proofs.BTree
