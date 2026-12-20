/-
  Kernel-checked Lean 4 helpers for Index B-Tree (`0x02`/`0x0A`) deletion:
  bound monotonicity (`indexTreeInv_mono_lo`), in-order predecessor extraction
  (`extractMaxIndex_spec`), and key-ordering helpers (Phase 2.6 — Module 4a of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.DeleteRebalanceIndex

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Index Bound Monotonicity & Predecessor Extraction (`extractMaxIndex_spec`) -/

theorem indexTreeInv_mono_lo :
    ∀ {h : Nat} {lo1 lo2 hi : Option IndexKey} {t : IndexTree},
      (match lo1, lo2 with
       | none, _ => True
       | some _, none => False
       | some a, some b => compareRecordBinary b a ≠ .lt) →
      IndexTreeInv lo2 hi h t →
      IndexTreeInv lo1 hi h t
  | 0, _, _, _, .leaf _ _, hLe, hv => by
      simp only [IndexTreeInv] at hv ⊢
      exact indexLeafEntriesValid_mono_lo hLe hv
  | _ + 1, _, _, _, .leaf _ _, _, hv => by simp [IndexTreeInv] at hv
  | 0, _, _, _, .interior _ _ _, _, hv => by simp [IndexTreeInv] at hv
  | h + 1, lo1, lo2, hi, .interior _ cells r, hLe, hv => by
      simp only [IndexTreeInv] at hv ⊢
      cases cells with
      | nil =>
          simp only [IndexCellsInv] at hv ⊢
          exact indexTreeInv_mono_lo hLe hv
      | cons hd rest =>
          rcases hd with ⟨c, ck⟩
          simp only [IndexCellsInv] at hv ⊢
          exact ⟨indexKeyInBounds_mono_lo hLe hv.1, indexTreeInv_mono_lo hLe hv.2.1, hv.2.2⟩

private theorem indexLeaf_extractMax {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) (hNe : entries ≠ []) :
    ∃ pred init, entries.reverse = pred :: init.reverse ∧
      indexKeyInBounds lo hi pred = true ∧
      indexLeafEntriesValid lo (some pred) init = true ∧
      init ++ [pred] = entries := by
  induction entries generalizing lo with
  | nil => exact absurd rfl hNe
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      cases rest with
      | nil =>
          refine ⟨ek, [], by simp, hv.1, rfl, rfl⟩
      | cons ek2 tl2 =>
          rcases ih hv.2 (by simp) with ⟨pred, init, hRev, hPredIn, hInitValid, hApp⟩
          refine ⟨pred, ek :: init, ?_, ?_, ?_, ?_⟩
          · simp only [List.reverse_cons, hRev, List.cons_append]
          · apply indexKeyInBounds_mono_lo _ hPredIn
            cases lo with
            | none => trivial
            | some l =>
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
                dsimp only; rw [hv.1.1]; decide
          · simp only [indexLeafEntriesValid, Bool.and_eq_true]
            refine ⟨?_, hInitValid⟩
            simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv hPredIn ⊢
            exact ⟨hv.1.1, cmp_lt_of_gt compareRecordBinary_lawful hPredIn.1⟩
          · simp only [List.cons_append, hApp]

theorem extractMaxIndex_spec :
    ∀ {h : Nat} {lo hi : Option IndexKey} {t : IndexTree},
      IndexTreeInv lo hi h t →
      IndexNonEmptyLeaves t →
      ∃ pred t', extractMaxIndex t = some (pred, t') ∧
        indexKeyInBounds lo hi pred = true ∧
        IndexTreeInv lo (some pred) h t' ∧
        AbsIndex t' ++ [(pred, ())] = AbsIndex t ∧
        t'.pages = t.pages
  | 0, lo, hi, .leaf p entries, hv, hNe => by
      simp only [IndexTreeInv] at hv
      simp only [IndexNonEmptyLeaves] at hNe
      rcases indexLeaf_extractMax hv hNe with ⟨pred, init, hRev, hPredIn, hInitValid, hApp⟩
      refine ⟨pred, .leaf p init, ?_, hPredIn, ?_, ?_, rfl⟩
      · simp only [extractMaxIndex, hRev, List.reverse_reverse]
      · simp only [IndexTreeInv]; exact hInitValid
      · have hMap := congrArg (List.map (fun k => (k, ()))) hApp
        simpa [AbsIndex, List.map_append] using hMap
  | _ + 1, _, _, .leaf _ _, hv, _ => by simp [IndexTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv, _ => by simp [IndexTreeInv] at hv
  | h + 1, lo, hi, .interior p cells r, hv, hNe => by
      simp only [IndexTreeInv] at hv
      simp only [IndexNonEmptyLeaves] at hNe
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' hi h cs r →
          ∃ pred r', extractMaxIndex r = some (pred, r') ∧
            indexKeyInBounds lo' hi pred = true ∧
            IndexCellsInv lo' (some pred) h cs r' ∧
            AbsIndex r' ++ [(pred, ())] = AbsIndex r ∧
            r'.pages = r.pages := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [IndexCellsInv] at hcs ⊢
            exact extractMaxIndex_spec hcs hNe.2
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [IndexCellsInv] at hcs
            rcases hcs with ⟨hck, hc, hrest⟩
            rcases ih hrest with ⟨pred, r', hEx, hPredIn, hRest', hAbs', hPages'⟩
            refine ⟨pred, r', hEx, ?_, ?_, hAbs', hPages'⟩
            · apply indexKeyInBounds_mono_lo _ hPredIn
              cases lo' with
              | none => trivial
              | some l =>
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                  dsimp only; rw [hck.1]; decide
            · simp only [IndexCellsInv]
              have hckPred : indexKeyInBounds lo' (some pred) ck = true := by
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck hPredIn ⊢
                exact ⟨hck.1, cmp_lt_of_gt compareRecordBinary_lawful hPredIn.1⟩
              exact ⟨hckPred, hc, hRest'⟩
      rcases go hv with ⟨pred, r', hEx, hPredIn, hCells', hAbs', hPages'⟩
      refine ⟨pred, .interior p cells r', by simp [extractMaxIndex, hEx], hPredIn, ?_, ?_, ?_⟩
      · simp only [IndexTreeInv]; exact hCells'
      · simp only [AbsIndex, List.append_assoc, hAbs']
      · simp only [IndexTree.pages, hPages']

/-! ### 2. Index Key Ordering Helpers -/

theorem index_all_gt_of_inv_gt {h : Nat} {ck : IndexKey} {hi : Option IndexKey}
    {t : IndexTree} {k : IndexKey}
    (hInv : IndexTreeInv (some ck) hi h t) (hKLe : compareRecordBinary k ck != .gt) :
    ∀ e ∈ AbsIndex t, compareRecordBinary e.1 k = .gt := by
  intro e he
  have hB := indexTreeInv_all_inBounds hInv e he
  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hB
  have hCkLtE : compareRecordBinary ck e.1 = .lt := cmp_lt_of_gt compareRecordBinary_lawful hB.1
  have hKLtE : compareRecordBinary k e.1 = .lt := by
    cases hCmp : compareRecordBinary k ck with
    | lt => exact compareRecordBinary_lawful.trans_lt k ck e.1 hCmp hCkLtE
    | eq => exact compareRecordBinary_lawful.lt_of_eq_of_lt k ck e.1 hCmp hCkLtE
    | gt => simp [hCmp] at hKLe
  exact cmp_gt_of_lt compareRecordBinary_lawful hKLtE

theorem index_all_lt_of_inv_lt {h : Nat} {lo : Option IndexKey} {ck : IndexKey}
    {t : IndexTree} {k : IndexKey}
    (hInv : IndexTreeInv lo (some ck) h t) (hKGe : compareRecordBinary k ck != .lt) :
    ∀ e ∈ AbsIndex t, compareRecordBinary e.1 k = .lt := by
  intro e he
  have hB := indexTreeInv_all_inBounds hInv e he
  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hB
  cases hCmp : compareRecordBinary k ck with
  | lt => simp [hCmp] at hKGe
  | eq =>
      have hCkEqK : compareRecordBinary ck k = .eq := cmp_eq_symm compareRecordBinary_lawful hCmp
      exact compareRecordBinary_lawful.lt_of_lt_of_eq e.1 ck k hB.2 hCkEqK
  | gt =>
      have hCkLtK : compareRecordBinary ck k = .lt := cmp_lt_of_gt compareRecordBinary_lawful hCmp
      exact compareRecordBinary_lawful.trans_lt e.1 ck k hB.2 hCkLtK

theorem index_cells_all_gt_of_inv_gt {h : Nat} {ck : IndexKey} {hi : Option IndexKey}
    {cs : List (IndexTree × IndexKey)} {r : IndexTree} {k : IndexKey}
    (hInv : IndexCellsInv (some ck) hi h cs r) (hKLe : compareRecordBinary k ck != .gt) :
    ∀ e ∈ AbsIndexCells cs ++ AbsIndex r, compareRecordBinary e.1 k = .gt := by
  have hTree : IndexTreeInv (some ck) hi (h + 1) (.interior 0 cs r) := by
    simp only [IndexTreeInv]; exact hInv
  exact index_all_gt_of_inv_gt hTree hKLe

end VSqlite.Proofs.BTree
