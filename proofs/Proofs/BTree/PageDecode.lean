/-
  Kernel-checked Lean 4 proofs for SQLite3 B-tree slotted-page decoding
  (`Proofs.BTree.PageDecode`).
  Proves `decodePage_sound` and `decodePage_total_corrupt`.
-/
import Specs.BTree.Page

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-- `sliceBytes bs off len` has length `len` whenever `off + len ≤ bs.length`. -/
theorem sliceBytes_length (bs : List UInt8) (off len : Nat) (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  unfold sliceBytes
  rw [List.length_take, List.length_drop]
  omega

/-- `intervalsDisjointBool` reflects `IntervalsDisjoint`. -/
theorem intervalsDisjointBool_iff (aStart aLen bStart bLen : Nat) :
    intervalsDisjointBool aStart aLen bStart bLen = true ↔
      IntervalsDisjoint aStart aLen bStart bLen := by
  unfold intervalsDisjointBool IntervalsDisjoint
  simp

/-- `pairwiseDisjointBool` reflects `PairwiseDisjoint`. -/
theorem pairwiseDisjointBool_iff :
    ∀ (xs : List (Nat × Nat)),
      pairwiseDisjointBool xs = true ↔ PairwiseDisjoint xs
  | [] => by simp [pairwiseDisjointBool, PairwiseDisjoint]
  | (s, l) :: rest => by
      simp only [pairwiseDisjointBool, PairwiseDisjoint, Bool.and_eq_true, List.all_eq_true,
        intervalsDisjointBool_iff]
      rw [pairwiseDisjointBool_iff rest]

/-- Soundness of `decodeCellsAux`: returns exactly `count` cells, each valid and in-bounds. -/
theorem decodeCellsAux_sound (kind : PageKind) (usable contentStart ptrArrayStart : Nat)
    (bytes : List UInt8) (hUsable : usable ≤ bytes.length) :
    ∀ (count idx : Nat) (cells : List CellSlot),
      decodeCellsAux kind usable contentStart ptrArrayStart bytes count idx = .ok cells →
      cells.length = count ∧
      ∀ c ∈ cells,
        0 < c.data.length ∧
        contentStart ≤ c.offset ∧
        c.offset + c.data.length ≤ usable ∧
        isValidCellBytes kind usable c.data = true := by
  intro count
  induction count with
  | zero =>
      intro idx cells h
      simp only [decodeCellsAux, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, by simp⟩
  | succ n ih =>
      intro idx cells h
      unfold decodeCellsAux at h
      cases hptr : readBeU16At bytes (ptrArrayStart + idx * 2) with
      | none => simp [hptr] at h
      | some ptr =>
          simp only [hptr] at h
          split at h
          · simp at h
          · rename_i hbounds
            cases hparse : parseCell kind usable (sliceBytes bytes ptr (usable - ptr)) with
            | error _ => simp [hparse] at h
            | ok res =>
                rcases res with ⟨pc, cellLen⟩
                simp only [hparse] at h
                split at h
                · simp at h
                · rename_i hlen
                  split at h
                  · rename_i hvalid
                    cases hrest : decodeCellsAux kind usable contentStart ptrArrayStart bytes n (idx + 1) with
                    | error _ => simp [hrest] at h
                    | ok rest =>
                        simp only [hrest, Except.ok.injEq] at h
                        subst h
                        have ⟨hrestLen, hrestValid⟩ := ih (idx + 1) rest hrest
                        have hptr_ge : contentStart ≤ ptr := by
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hbounds; omega
                        have hcellLen_pos : 0 < cellLen := by
                          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen; omega
                        have hend_le : ptr + cellLen ≤ usable := by
                          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen; omega
                        have hdataLen : (sliceBytes bytes ptr cellLen).length = cellLen :=
                          sliceBytes_length bytes ptr cellLen (by omega)
                        refine ⟨by simp [hrestLen], ?_⟩
                        intro c hc
                        simp only [List.mem_cons] at hc
                        rcases hc with rfl | hmem
                        · exact ⟨by simp [hdataLen]; omega, hptr_ge, by simp [hdataLen]; omega, hvalid⟩
                        · exact hrestValid c hmem
                  · simp at h

/-- Soundness of `decodeFreeblocksAux`: every freeblock is in-bounds with size `≥ 4`,
    and the chain is strictly increasing and non-overlapping. -/
theorem decodeFreeblocksAux_sound (usable contentStart : Nat) (bytes : List UInt8) :
    ∀ (fuel curFb : Nat) (fbs : List Freeblock),
      decodeFreeblocksAux usable contentStart bytes fuel curFb = .ok fbs →
      (∀ fb ∈ fbs,
        minFreeblockSize ≤ fb.size ∧
        contentStart ≤ fb.offset ∧
        fb.offset + fb.size ≤ usable) ∧
      FreeblockChainOrdered fbs ∧
      (∀ fb rest, fbs = fb :: rest → curFb ≤ fb.offset) := by
  intro fuel
  induction fuel with
  | zero =>
      intro curFb fbs h
      cases curFb with
      | zero =>
          simp only [decodeFreeblocksAux, Except.ok.injEq] at h
          subst h
          exact ⟨by simp, trivial, by simp⟩
      | succ k =>
          simp [decodeFreeblocksAux] at h
  | succ f ih =>
      intro curFb fbs h
      cases curFb with
      | zero =>
          simp only [decodeFreeblocksAux, Except.ok.injEq] at h
          subst h
          exact ⟨by simp, trivial, by simp⟩
      | succ k =>
          simp only [decodeFreeblocksAux] at h
          split at h
          · simp at h
          · rename_i hcurBounds
            cases hnext : readBeU16At bytes (k + 1) with
            | none => simp [hnext] at h
            | some nextFb =>
                cases hsize : readBeU16At bytes (k + 1 + 2) with
                | none => simp [hnext, hsize] at h
                | some fbSize =>
                    simp only [hnext, hsize] at h
                    split at h
                    · simp at h
                    · rename_i hsizeBounds
                      split at h
                      · simp at h
                      · rename_i horder
                        cases hrest : decodeFreeblocksAux usable contentStart bytes f nextFb with
                        | error _ => simp [hrest] at h
                        | ok rest =>
                            simp only [hrest, Except.ok.injEq] at h
                            subst h
                            have ⟨hrestValid, hrestOrd, hrestHead⟩ := ih nextFb rest hrest
                            have hcurGe : contentStart ≤ k + 1 := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcurBounds; omega
                            have hszGe : minFreeblockSize ≤ fbSize := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at hsizeBounds; omega
                            have hendLe : k + 1 + fbSize ≤ usable := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at hsizeBounds; omega
                            refine ⟨?_, ?_, ?_⟩
                            · intro fb hmem
                              simp only [List.mem_cons] at hmem
                              rcases hmem with rfl | hm
                              · exact ⟨hszGe, hcurGe, hendLe⟩
                              · exact hrestValid fb hm
                            · cases rest with
                              | nil => trivial
                              | cons fb2 tail =>
                                  have hnextNe0 : nextFb ≠ 0 := by
                                    intro h0
                                    subst h0
                                    cases f <;> simp [decodeFreeblocksAux] at hrest
                                  have hnextGe : k + 1 + fbSize ≤ nextFb := by
                                    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at horder
                                    omega
                                  have hfb2Ge : nextFb ≤ fb2.offset := hrestHead fb2 tail rfl
                                  exact ⟨by simp; omega, hrestOrd⟩
                            · intro fb rest' heq
                              injection heq with hfb _
                              subst hfb
                              exact Nat.le_refl (k + 1)

/-- **Theorem 1 (`decodePage_sound`)**: Any page successfully decoded by `decodePage`
    satisfies the full structural invariant `PageInv`. -/
theorem decodePage_sound (cfg : PageConfig) (bytes : List UInt8) (p : Page)
    (h : decodePage cfg bytes = .ok p) :
    PageInv p := by
  unfold decodePage at h
  split at h
  · simp at h
  · rename_i hcfgLen
    have hcfgValid : cfg.isValid = true := by
      cases hv : cfg.isValid <;> simp_all
    have hbytesLen : bytes.length = cfg.pageSize := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hcfgLen
      omega
    cases hkindByte : bytes[cfg.headerOffset]? with
    | none => simp [hkindByte] at h
    | some kb =>
        simp only [hkindByte] at h
        cases hkind : PageKind.fromByte kb with
        | error _ => simp [hkind] at h
        | ok kind =>
            simp only [hkind] at h
            cases hfb : readBeU16At bytes (cfg.headerOffset + 1) with
            | none => simp [hfb] at h
            | some firstFb =>
                cases hcc : readBeU16At bytes (cfg.headerOffset + 3) with
                | none => simp [hfb, hcc] at h
                | some cellCount =>
                    cases hcs : readBeU16At bytes (cfg.headerOffset + 5) with
                    | none => simp [hfb, hcc, hcs] at h
                    | some rawContentStart =>
                        cases hfrag : bytes[cfg.headerOffset + 7]? with
                        | none => simp [hfb, hcc, hcs, hfrag] at h
                        | some fragBytes =>
                            simp only [hfb, hcc, hcs, hfrag] at h
                            let contentStart := if rawContentStart == 0 then 65536 else rawContentStart
                            have hrest :
                                ∀ (rmc : Option UInt32),
                                  rmc.isSome = kind.isInterior →
                                  (if (decide (cfg.headerOffset + kind.headerSize + 2 * cellCount > contentStart) ||
                                       decide (contentStart > cfg.usableSize)) = true then
                                     Except.error Error.corrupt
                                   else
                                     match decodeCellsAux kind cfg.usableSize contentStart
                                         (cfg.headerOffset + kind.headerSize) bytes cellCount 0 with
                                     | Except.error _ => Except.error Error.corrupt
                                     | Except.ok cells =>
                                         match decodeFreeblocksAux cfg.usableSize contentStart
                                             bytes (cfg.usableSize / minFreeblockSize) firstFb with
                                         | Except.error _ => Except.error Error.corrupt
                                         | Except.ok freeblocks =>
                                             let p' : Page := {
                                               cfg := cfg, kind := kind, rightMostChild := rmc,
                                               cellContentStart := contentStart,
                                               fragmentedFreeBytes := fragBytes,
                                               cells := cells, freeblocks := freeblocks,
                                               pageOneHeader := sliceBytes bytes 0 cfg.headerOffset,
                                               reservedTrailer := sliceBytes bytes cfg.usableSize cfg.reservedBytes }
                                             if pairwiseDisjointBool p'.allExtents = true then
                                               Except.ok p'
                                             else Except.error Error.corrupt) = Except.ok p →
                                  PageInv p := by
                              intro rmc hrmcMatch h
                              split at h
                              · simp at h
                              · rename_i hptrBounds
                                have hptrLe : cfg.headerOffset + kind.headerSize + 2 * cellCount ≤ contentStart := by
                                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hptrBounds; omega
                                have hcsLe : contentStart ≤ cfg.usableSize := by
                                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hptrBounds; omega
                                cases hcells : decodeCellsAux kind cfg.usableSize contentStart
                                    (cfg.headerOffset + kind.headerSize) bytes cellCount 0 with
                                | error _ => simp [hcells] at h
                                | ok cells =>
                                    simp only [hcells] at h
                                    cases hfbs : decodeFreeblocksAux cfg.usableSize contentStart
                                        bytes (cfg.usableSize / minFreeblockSize) firstFb with
                                    | error _ => simp [hfbs] at h
                                    | ok freeblocks =>
                                        simp only [hfbs] at h
                                        split at h
                                        · rename_i hdisj
                                          simp only [Except.ok.injEq] at h
                                          subst h
                                          have hUsableLe : cfg.usableSize ≤ bytes.length := by
                                            unfold PageConfig.usableSize; omega
                                          have ⟨hcellsLen, hcellsValid⟩ :=
                                            decodeCellsAux_sound kind cfg.usableSize contentStart
                                              (cfg.headerOffset + kind.headerSize) bytes hUsableLe
                                              cellCount 0 cells hcells
                                          have ⟨hfbsValid, hfbsOrd, _⟩ :=
                                            decodeFreeblocksAux_sound cfg.usableSize contentStart
                                              bytes (cfg.usableSize / minFreeblockSize) firstFb freeblocks hfbs
                                          have hresLe : cfg.usableSize + cfg.reservedBytes ≤ bytes.length := by
                                            unfold PageConfig.usableSize
                                            unfold PageConfig.isValid isValidPageSizeNat at hcfgValid
                                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                                              decide_eq_true_eq] at hcfgValid
                                            omega
                                          exact {
                                            cfgValid := hcfgValid
                                            rmcMatchesKind := hrmcMatch
                                            pageOneHeaderLen := sliceBytes_length bytes 0 cfg.headerOffset (by omega)
                                            reservedTrailerLen := sliceBytes_length bytes cfg.usableSize cfg.reservedBytes hresLe
                                            headerBeforeContent := by
                                              unfold Page.headerAndPointerEnd
                                              simp only [hcellsLen]
                                              exact hptrLe
                                            contentWithinUsable := hcsLe
                                            cellsValid := hcellsValid
                                            freeblocksValid := hfbsValid
                                            freeblocksOrdered := hfbsOrd
                                            extentsDisjoint := (pairwiseDisjointBool_iff _).mp hdisj
                                          }
                                        · simp at h
                            cases hint : kind.isInterior with
                            | true =>
                                simp only [hint, ite_true] at h
                                cases hr32 : readBeU32At bytes (cfg.headerOffset + 8) with
                                | none => simp [hr32] at h
                                | some rmcVal =>
                                    simp only [hr32] at h
                                    exact hrest (some rmcVal) (by simp [hint]) h
                            | false =>
                                simp only [hint, Bool.false_eq_true, ite_false] at h
                                exact hrest none (by simp [hint]) h

/-- **Theorem 2 (`decodePage_total_corrupt`)**: `decodePage` is total and classifies every
    input into either a valid page satisfying `PageInv` or `.error .corrupt` (never any
    other error variant). -/
theorem decodePage_total_corrupt (cfg : PageConfig) (bytes : List UInt8) :
    (∃ p, decodePage cfg bytes = .ok p ∧ PageInv p) ∨
    decodePage cfg bytes = .error .corrupt := by
  cases h : decodePage cfg bytes with
  | ok p =>
      exact Or.inl ⟨p, rfl, decodePage_sound cfg bytes p h⟩
  | error e =>
      right
      have he : e = .corrupt := by
        unfold decodePage at h
        split at h
        · exact Except.error.inj h.symm
        · cases h1 : bytes[cfg.headerOffset]? with
          | none => simp [h1] at h; exact h.symm
          | some kb =>
              simp only [h1] at h
              cases h2 : PageKind.fromByte kb with
              | error _ => simp [h2] at h; exact h.symm
              | ok kind =>
                  simp only [h2] at h
                  cases h3 : readBeU16At bytes (cfg.headerOffset + 1) with
                  | none => simp [h3] at h; exact h.symm
                  | some firstFb =>
                      cases h4 : readBeU16At bytes (cfg.headerOffset + 3) with
                      | none => simp [h3, h4] at h; exact h.symm
                      | some cellCount =>
                          cases h5 : readBeU16At bytes (cfg.headerOffset + 5) with
                          | none => simp [h3, h4, h5] at h; exact h.symm
                          | some rawCs =>
                              cases h6 : bytes[cfg.headerOffset + 7]? with
                              | none => simp [h3, h4, h5, h6] at h; exact h.symm
                              | some frag =>
                                  simp only [h3, h4, h5, h6] at h
                                  let cs := if rawCs == 0 then 65536 else rawCs
                                  have hrest :
                                      ∀ (rmc : Option UInt32),
                                        (if (decide (cfg.headerOffset + kind.headerSize + 2 * cellCount > cs) ||
                                             decide (cs > cfg.usableSize)) = true then
                                           Except.error Error.corrupt
                                         else
                                           match decodeCellsAux kind cfg.usableSize cs
                                               (cfg.headerOffset + kind.headerSize) bytes cellCount 0 with
                                           | Except.error _ => Except.error Error.corrupt
                                           | Except.ok cells =>
                                               match decodeFreeblocksAux cfg.usableSize cs bytes
                                                   (cfg.usableSize / minFreeblockSize) firstFb with
                                               | Except.error _ => Except.error Error.corrupt
                                               | Except.ok freeblocks =>
                                                   let p' : Page := {
                                                     cfg := cfg, kind := kind, rightMostChild := rmc,
                                                     cellContentStart := cs, fragmentedFreeBytes := frag,
                                                     cells := cells, freeblocks := freeblocks,
                                                     pageOneHeader := sliceBytes bytes 0 cfg.headerOffset,
                                                     reservedTrailer := sliceBytes bytes cfg.usableSize cfg.reservedBytes }
                                                   if pairwiseDisjointBool p'.allExtents = true then
                                                     Except.ok p'
                                                   else Except.error Error.corrupt) = Except.error e →
                                        e = .corrupt := by
                                    intro rmc h
                                    split at h
                                    · exact Except.error.inj h.symm
                                    · cases h7 : decodeCellsAux kind cfg.usableSize cs
                                          (cfg.headerOffset + kind.headerSize) bytes cellCount 0 with
                                      | error _ => simp [h7] at h; exact h.symm
                                      | ok cells =>
                                          simp only [h7] at h
                                          cases h8 : decodeFreeblocksAux cfg.usableSize cs bytes
                                              (cfg.usableSize / minFreeblockSize) firstFb with
                                          | error _ => simp [h8] at h; exact h.symm
                                          | ok fbs =>
                                              simp only [h8] at h
                                              split at h
                                              · simp at h
                                              · exact Except.error.inj h.symm
                                  cases hint : kind.isInterior with
                                  | true =>
                                      simp only [hint, ite_true] at h
                                      cases hr32 : readBeU32At bytes (cfg.headerOffset + 8) with
                                      | none => simp [hr32] at h; exact h.symm
                                      | some rmcVal =>
                                          simp only [hr32] at h
                                          exact hrest (some rmcVal) h
                                  | false =>
                                      simp only [hint, Bool.false_eq_true, ite_false] at h
                                      exact hrest none h
      subst he
      rfl

end VSqlite.Proofs.BTree
