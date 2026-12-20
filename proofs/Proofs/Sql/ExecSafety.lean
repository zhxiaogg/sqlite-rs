/-
  Kernel-checked Lean 4 proofs for Phase 3.2 MVP Typed Relational Executor safety
  (`Specs.Sql.ExecSafety`):
  1. `exec_preserves_schema` — read-only/DML queries preserve table column arity &
     schema metadata; DDL preserves catalog consistency.
  2. `limit_cardinality_bound` and `sort_preserves_length` — `LIMIT`/`OFFSET`
     cardinality upper bound and `ORDER BY` sort length preservation.
  3. `exec_write_guard_and_rollback_atomic` — no mutation occurs outside an active
     write transaction, and statement errors roll back cleanly to the pre-statement
     snapshot / `idle`.
-/
import Specs.Sql.ExecSafety
import Proofs.Sql.TxState

namespace VSqlite.Proofs.Sql

open VSqlite.Specs.Sql

/-! ### 1. Cardinality & Length Bounds (`LIMIT`/`OFFSET` and `ORDER BY`) -/

/-- `applyLimit` never yields more than `limit` rows. -/
theorem limit_cardinality_bound (limit offset : Nat) (rows : List Row) :
    (applyLimit limit offset rows).length ≤ limit := by
  unfold applyLimit
  exact Nat.le_trans (List.length_take_le limit (rows.drop offset)) (Nat.le_refl limit)

/-- Helper: `insertSorted` increments list length by exactly 1. -/
private theorem insertSorted_length (le : Row → Row → Bool) (x : Row) :
    ∀ (ys : List Row), (insertSorted le x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
      unfold insertSorted
      cases le x y <;> simp [insertSorted_length le x ys]

/-- `applySort` preserves the exact number of input rows. -/
theorem sort_preserves_length (le : Row → Row → Bool) :
    ∀ (rows : List Row), (applySort le rows).length = rows.length
  | [] => rfl
  | x :: xs => by
      unfold applySort
      rw [insertSorted_length, sort_preserves_length le xs]
      rfl

/-! ### 2. Schema & Catalog Consistency Preservation -/

private theorem findTable_mem {cat : CatalogState} {name : String} {t : TableState}
    (h : findTable cat name = some t) :
    t ∈ cat ∧ t.schema.name = name := by
  unfold findTable at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, beq_iff_eq.mp hpred⟩

private theorem unique_table_eq {cat : CatalogState}
    (hnodup : (cat.map (fun t => t.schema.name)).Nodup)
    {t1 t2 : TableState} (h1 : t1 ∈ cat) (h2 : t2 ∈ cat)
    (heq : t1.schema.name = t2.schema.name) :
    t1 = t2 := by
  induction cat with
  | nil => cases h1
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, htl_nodup⟩
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exfalso
          apply hnotmem
          rw [heq]
          exact List.mem_map_of_mem h2'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exfalso
          apply hnotmem
          rw [← heq]
          exact List.mem_map_of_mem h1'
        · exact ih htl_nodup h1' h2'

private theorem updateTableRows_preserves_names (cat : CatalogState) (name : String)
    (f : List (Int × Row) → List (Int × Row)) :
    (updateTableRows cat name f).map (fun t => t.schema.name) =
      cat.map (fun t => t.schema.name) := by
  unfold updateTableRows
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def]
  by_cases h : (t.schema.name == name) = true <;> simp [h]

private theorem updateTableRows_preserves_schemas (cat : CatalogState) (name : String)
    (f : List (Int × Row) → List (Int × Row)) :
    (updateTableRows cat name f).map (fun t => t.schema) =
      cat.map (fun t => t.schema) := by
  unfold updateTableRows
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_def]
  by_cases h : (t.schema.name == name) = true <;> simp [h]

private theorem nodup_filter_names {cat : CatalogState} {name : String}
    (hnodup : (cat.map (fun t => t.schema.name)).Nodup) :
    ((dropTableByName cat name).map (fun t => t.schema.name)).Nodup := by
  induction cat with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, htl⟩
      unfold dropTableByName
      simp only [List.filter_cons]
      cases hne : (hd.schema.name != name) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih htl
      | true =>
          simp only [↓reduceIte, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih htl⟩
          intro hmem
          apply hnotmem
          rcases List.mem_map.mp hmem with ⟨u, hu_filt, hu_eq⟩
          have hu_tl : u ∈ tl := (List.mem_filter.mp hu_filt).1
          rw [← hu_eq]
          exact List.mem_map_of_mem hu_tl

private theorem hasTable_false_not_mem_names {cat : CatalogState} {name : String}
    (h : hasTable cat name = false) :
    name ∉ cat.map (fun t => t.schema.name) := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨t, ht_mem, ht_eq⟩
  unfold hasTable at h
  have hany : cat.any (fun t => t.schema.name == name) = true :=
    List.any_eq_true.mpr ⟨t, ht_mem, beq_iff_eq.mpr ht_eq⟩
  rw [hany] at h
  cases h

private theorem upsert_preserves_catalog {cat : CatalogState} {tbl : String}
    {rowid : Int} {row : Row} {tFound : TableState}
    (hvalid : ∀ t ∈ cat, TableArityValid t)
    (hnodup : (cat.map (fun t => t.schema.name)).Nodup)
    (hfind : findTable cat tbl = some tFound)
    (hrow_len : row.length = tFound.schema.colCount) :
    CatalogConsistent (updateTableRows cat tbl (fun rs => upsertRow rs rowid row)) := by
  have ⟨htFound_mem, htFound_name⟩ := findTable_mem hfind
  refine ⟨?_, ?_⟩
  · intro t' ht'
    unfold updateTableRows at ht'
    rcases List.mem_map.mp ht' with ⟨t, ht_mem, rfl⟩
    have ht_valid := hvalid t ht_mem
    by_cases hname : (t.schema.name == tbl) = true
    · simp only [hname, ↓reduceIte]
      have ht_eq_name : t.schema.name = tFound.schema.name := by
        rw [beq_iff_eq.mp hname, htFound_name]
      have ht_eq : t = tFound :=
        unique_table_eq hnodup ht_mem htFound_mem ht_eq_name
      refine ⟨ht_valid.1, ht_valid.2.1, ?_⟩
      intro r hr
      unfold upsertRow at hr
      rcases List.mem_cons.mp hr with rfl | hr_filt
      · rw [hrow_len, ht_eq]
      · exact ht_valid.2.2 r (List.mem_filter.mp hr_filt).1
    · simp only [hname, Bool.false_eq_true, ↓reduceIte]
      exact ht_valid
  · rw [updateTableRows_preserves_names]
    exact hnodup

/-- Read-only queries and DML preserve every table's schema & column arity;
    DDL (`createTable`, `dropTable`) preserves full `CatalogConsistent`. -/
theorem exec_preserves_schema (s s' : ExecState) (act : ExecAction)
    (hcat : CatalogConsistent s.catalog)
    (hact : act ≠ .rollbackStmtOnError)
    (hstep : execStep s act = some s') :
    CatalogConsistent s'.catalog ∧
    (∀ tbl, act = .select tbl → s'.catalog = s.catalog) ∧
    (∀ tbl rowid row, act = .insertRow tbl rowid row →
      s'.catalog.map (fun t => t.schema) = s.catalog.map (fun t => t.schema)) ∧
    (∀ tbl rowid row, act = .updateRow tbl rowid row →
      s'.catalog.map (fun t => t.schema) = s.catalog.map (fun t => t.schema)) ∧
    (∀ tbl rowid, act = .deleteRow tbl rowid →
      s'.catalog.map (fun t => t.schema) = s.catalog.map (fun t => t.schema)) := by
  rcases hcat with ⟨hvalid, hnodup⟩
  cases act with
  | rollbackStmtOnError =>
      exact absurd rfl hact
  | select tbl =>
      simp only [execStep] at hstep
      by_cases hhas : hasTable s.catalog tbl = true
      · simp only [hhas, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨⟨hvalid, hnodup⟩, ?_, ?_, ?_, ?_⟩
        · intro _ _; rfl
        · intro _ _ _ h; cases h
        · intro _ _ _ h; cases h
        · intro _ _ h; cases h
      · simp only [hhas] at hstep
        cases hstep
  | insertRow tbl rowid row =>
      simp only [execStep] at hstep
      cases htx : step s.tx .write with
      | none => simp only [htx] at hstep; cases hstep
      | some tx' =>
          simp only [htx] at hstep
          cases hfind : findTable s.catalog tbl with
          | none => simp only [hfind] at hstep; cases hstep
          | some tFound =>
              simp only [hfind] at hstep
              by_cases hlen : (row.length == tFound.schema.colCount) = true
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                refine ⟨upsert_preserves_catalog hvalid hnodup hfind (beq_iff_eq.mp hlen),
                  ?_, ?_, ?_, ?_⟩
                · intro _ h; cases h
                · intro _ _ _ _; dsimp only; exact updateTableRows_preserves_schemas s.catalog tbl _
                · intro _ _ _ h; cases h
                · intro _ _ h; cases h
              · simp only [hlen] at hstep
                cases hstep
  | updateRow tbl rowid row =>
      simp only [execStep] at hstep
      cases htx : step s.tx .write with
      | none => simp only [htx] at hstep; cases hstep
      | some tx' =>
          simp only [htx] at hstep
          cases hfind : findTable s.catalog tbl with
          | none => simp only [hfind] at hstep; cases hstep
          | some tFound =>
              simp only [hfind] at hstep
              by_cases hlen : (row.length == tFound.schema.colCount) = true
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                refine ⟨upsert_preserves_catalog hvalid hnodup hfind (beq_iff_eq.mp hlen),
                  ?_, ?_, ?_, ?_⟩
                · intro _ h; cases h
                · intro _ _ _ h; cases h
                · intro _ _ _ _; dsimp only; exact updateTableRows_preserves_schemas s.catalog tbl _
                · intro _ _ h; cases h
              · simp only [hlen] at hstep
                cases hstep
  | deleteRow tbl rowid =>
      simp only [execStep] at hstep
      cases htx : step s.tx .write with
      | none => simp only [htx] at hstep; cases hstep
      | some tx' =>
          simp only [htx] at hstep
          by_cases hhas : hasTable s.catalog tbl = true
          · simp only [hhas, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · intro t' ht'
              unfold updateTableRows at ht'
              rcases List.mem_map.mp ht' with ⟨t, ht_mem, rfl⟩
              have ht_valid := hvalid t ht_mem
              by_cases hname : (t.schema.name == tbl) = true
              · simp only [hname, ↓reduceIte]
                refine ⟨ht_valid.1, ht_valid.2.1, ?_⟩
                intro r hr
                unfold removeRow at hr
                exact ht_valid.2.2 r (List.mem_filter.mp hr).1
              · simp only [hname, Bool.false_eq_true, ↓reduceIte]
                exact ht_valid
            · rw [updateTableRows_preserves_names]
              exact hnodup
            · intro _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ _; dsimp only; exact updateTableRows_preserves_schemas s.catalog tbl _
          · simp only [hhas] at hstep
            cases hstep
  | createTable name colCount rootpage =>
      simp only [execStep] at hstep
      cases htx : step s.tx .write with
      | none => simp only [htx] at hstep; cases hstep
      | some tx' =>
          simp only [htx] at hstep
          by_cases hcond : (decide (colCount > 0) && decide (rootpage > 0) &&
              !hasTable s.catalog name) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            rcases hcond with ⟨⟨hcol, hroot⟩, hnot⟩
            refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · intro t' ht'
              rcases List.mem_cons.mp ht' with rfl | ht_old
              · refine ⟨hcol, hroot, ?_⟩
                intro r hr
                cases hr
              · exact hvalid t' ht_old
            · simp only [List.map_cons, List.nodup_cons]
              exact ⟨hasTable_false_not_mem_names hnot, hnodup⟩
            · intro _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ h; cases h
          · simp only [hcond] at hstep
            cases hstep
  | dropTable name =>
      simp only [execStep] at hstep
      cases htx : step s.tx .write with
      | none => simp only [htx] at hstep; cases hstep
      | some tx' =>
          simp only [htx] at hstep
          by_cases hhas : hasTable s.catalog name = true
          · simp only [hhas, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · intro t' ht'
              unfold dropTableByName at ht'
              exact hvalid t' (List.mem_filter.mp ht').1
            · exact nodup_filter_names hnodup
            · intro _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ _ h; cases h
            · intro _ _ h; cases h
          · simp only [hhas] at hstep
            cases hstep

/-! ### 3. Write-Guard Enforcement & Atomic Statement Rollback -/

/-- No mutating DML/DDL action can succeed outside an active write transaction,
    and any statement error (`rollbackStmtOnError`) rolls back atomically to either
    `(idle, committedEpoch, committedCatalog)` (for `autoWriteTx`) or
    `(explicitWriteTx, snap, catSnap)` (for `explicitWriteTx`). -/
theorem exec_write_guard_and_rollback_atomic :
    (∀ (s : ExecState) (act : ExecAction),
      act.isMutating = true →
      (s.tx.state = .idle ∨ s.tx.state = .readTx) →
      execStep s act = none) ∧
    (∀ (s s' : ExecState),
      execStep s .rollbackStmtOnError = some s' →
      (s'.tx.state = .idle ∧
        s'.tx.workingEpoch = s.tx.committedEpoch ∧
        s'.catalog = s.committedCatalog ∧
        s'.stmtCatalogSnapshot = none) ∨
      (s.tx.state = .explicitWriteTx ∧
        s'.tx.state = .explicitWriteTx ∧
        (∃ snap, s.tx.stmtSnapshot = some snap ∧ s'.tx.workingEpoch = snap) ∧
        (∃ catSnap, s.stmtCatalogSnapshot = some catSnap ∧ s'.catalog = catSnap) ∧
        s'.stmtCatalogSnapshot = none)) := by
  constructor
  · intro s act hmut hstate
    have hno : step s.tx .write = none := write_rejected_when_idle_or_read s.tx hstate
    cases act with
    | select _ => simp [ExecAction.isMutating] at hmut
    | rollbackStmtOnError => simp [ExecAction.isMutating] at hmut
    | insertRow _ _ _ | updateRow _ _ _ | deleteRow _ _ | createTable _ _ _ | dropTable _ =>
        simp [execStep, hno]
  · intro s s' hstep
    unfold execStep at hstep
    cases htx : step s.tx .rollbackStmtOnError with
    | none => simp [htx] at hstep
    | some tx' =>
        simp [htx] at hstep
        have hrb := rollback_restores_idle_or_snapshot s.tx tx' htx
        cases hstate : s.tx.state with
        | idle | readTx =>
            simp [hstate] at hstep
        | autoWriteTx =>
            simp [hstate] at hstep
            cases hstep
            rcases hrb with ⟨hst, hwe, _, _⟩ | ⟨hexp, _⟩
            · exact Or.inl ⟨hst, hwe, rfl, rfl⟩
            · rw [hstate] at hexp; cases hexp
        | explicitWriteTx =>
            simp [hstate] at hstep
            cases hcs : s.stmtCatalogSnapshot with
            | none => simp [hcs] at hstep
            | some catSnap =>
                simp [hcs] at hstep
                cases hstep
                rcases hrb with ⟨hst, _⟩ | ⟨_, hst', snap, hsnap, hwe, _, _⟩
                · unfold step at htx
                  simp [hstate] at htx
                  cases hs : s.tx.stmtSnapshot with
                  | none => simp [hs] at htx
                  | some sn =>
                      simp [hs] at htx
                      cases htx
                      cases hst
                · exact Or.inr ⟨rfl, hst', ⟨snap, hsnap, hwe⟩, ⟨catSnap, rfl, rfl⟩, rfl⟩

end VSqlite.Proofs.Sql
