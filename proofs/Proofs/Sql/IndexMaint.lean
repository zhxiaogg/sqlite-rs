/-
  Kernel-checked Lean 4 proofs for Phase 3.3 Secondary Index Maintenance
  (`Specs.Sql.IndexMaint`):
  1. `index_key_encoding_injective`
  2. `index_maint_insert_delete_consistent`
  3. `unique_violation_rolls_back_atomically`

  Zero `sorry`, zero `bv_decide`/`native_decide`, kernel-only axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Specs.Sql.IndexMaint

namespace VSqlite.Proofs.Sql

open VSqlite.Specs.Sql

private theorem getLast?_encodeIndexKey (cols : List SqlValue) (r : Int) :
    (encodeIndexKey cols r).getLast? = some (SqlValue.integer r) := by
  simp [encodeIndexKey]

private theorem dropLast_encodeIndexKey (cols : List SqlValue) (r : Int) :
    (encodeIndexKey cols r).dropLast = cols := by
  simp [encodeIndexKey]

/-- **Theorem 1:** SQLite3 index key encoding `(indexed_cols, rowid)` is injective,
    ensuring distinct `(indexed_cols, rowid)` pairs map to distinct index entries. -/
theorem index_key_encoding_injective
    (cols₁ cols₂ : List SqlValue) (r₁ r₂ : Int)
    (h : encodeIndexKey cols₁ r₁ = encodeIndexKey cols₂ r₂) :
    cols₁ = cols₂ ∧ r₁ = r₂ := by
  have hDrop : (encodeIndexKey cols₁ r₁).dropLast = (encodeIndexKey cols₂ r₂).dropLast :=
    congrArg List.dropLast h
  have hLast : (encodeIndexKey cols₁ r₁).getLast? = (encodeIndexKey cols₂ r₂).getLast? :=
    congrArg List.getLast? h
  rw [dropLast_encodeIndexKey, dropLast_encodeIndexKey] at hDrop
  rw [getLast?_encodeIndexKey, getLast?_encodeIndexKey] at hLast
  exact ⟨hDrop, by injection hLast with hVal; injection hVal⟩

/-- Corollary: distinct `rowid`s always produce distinct index keys regardless of
    the indexed column values. -/
theorem distinct_rowids_have_distinct_index_keys
    (spec : IndexSpec) (r₁ r₂ : Int) (row₁ row₂ : Row)
    (hne : r₁ ≠ r₂) :
    rowIndexKey spec r₁ row₁ ≠ rowIndexKey spec r₂ row₂ := by
  intro hEq
  have ⟨_, hr⟩ := index_key_encoding_injective _ _ _ _ hEq
  exact hne hr

private theorem nodup_filter_rowid {rows : List (Int × Row)} (rowid : Int)
    (hNodup : (rows.map Prod.fst).Nodup) :
    ((rows.filter (fun r => r.1 != rowid)).map Prod.fst).Nodup := by
  induction rows with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      have hTail := ih hNodup.2
      by_cases hKeep : (hd.1 != rowid) = true
      · simp only [List.filter_cons, hKeep, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, hTail⟩
        intro hMem
        rw [List.mem_map] at hMem
        rcases hMem with ⟨r, hr, hFst⟩
        rw [List.mem_filter] at hr
        exact hNodup.1 (hFst ▸ List.mem_map_of_mem hr.1)
      · simp only [List.filter_cons, Bool.not_eq_true] at *
        simp [hKeep, hTail]

private theorem nodup_upsertRow {rows : List (Int × Row)} (rowid : Int) (row : Row)
    (hNodup : (rows.map Prod.fst).Nodup) :
    ((upsertRow rows rowid row).map Prod.fst).Nodup := by
  unfold upsertRow
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, nodup_filter_rowid rowid hNodup⟩
  intro hMem
  rw [List.mem_map] at hMem
  rcases hMem with ⟨r, hr, hFst⟩
  rw [List.mem_filter] at hr
  have hNe : r.1 ≠ rowid := by simpa using hr.2
  exact hNe hFst

private theorem maintDelete_consistent
    (spec : IndexSpec) (rows : List (Int × Row)) (entries : IndexState) (rowid : Int)
    (hCons : TableIndexConsistent spec rows entries) :
    TableIndexConsistent spec (maintDelete rows entries rowid).1 (maintDelete rows entries rowid).2 := by
  rcases hCons with ⟨hNodup, hIff⟩
  refine ⟨nodup_filter_rowid rowid hNodup, ?_⟩
  intro k
  simp only [maintDelete, removeRow, removeIndexEntriesForRowid, List.mem_filter]
  constructor
  · rintro ⟨hkIn, hkLast⟩
    rcases (hIff k).mp hkIn with ⟨r, hrIn, rfl⟩
    refine ⟨r, ⟨hrIn, ?_⟩, rfl⟩
    rw [rowIndexKey, getLast?_encodeIndexKey] at hkLast
    simpa using hkLast
  · rintro ⟨r, ⟨hrIn, hrNe⟩, rfl⟩
    refine ⟨(hIff _).mpr ⟨r, hrIn, rfl⟩, ?_⟩
    rw [rowIndexKey, getLast?_encodeIndexKey]
    simpa using hrNe

private theorem maintInsert_consistent
    (spec : IndexSpec) (rows : List (Int × Row)) (entries : IndexState) (rowid : Int) (row : Row)
    (hCons : TableIndexConsistent spec rows entries) :
    TableIndexConsistent spec (maintInsert spec rows entries rowid row).1
      (maintInsert spec rows entries rowid row).2 := by
  rcases hCons with ⟨hNodup, hIff⟩
  refine ⟨nodup_upsertRow rowid row hNodup, ?_⟩
  intro k
  simp only [maintInsert, upsertRow, removeIndexEntriesForRowid, List.mem_cons, List.mem_filter]
  constructor
  · rintro (rfl | ⟨hkIn, hkLast⟩)
    · exact ⟨(rowid, row), Or.inl rfl, rfl⟩
    · rcases (hIff k).mp hkIn with ⟨r, hrIn, rfl⟩
      refine ⟨r, Or.inr ⟨hrIn, ?_⟩, rfl⟩
      rw [rowIndexKey, getLast?_encodeIndexKey] at hkLast
      simpa using hkLast
  · rintro ⟨r, (rfl | ⟨hrIn, hrNe⟩), rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(hIff _).mpr ⟨r, hrIn, rfl⟩, ?_⟩
      rw [rowIndexKey, getLast?_encodeIndexKey]
      simpa using hrNe

/-- **Theorem 2:** Maintaining `(tableRows, indexEntries)` via `maintInsert` and
    `maintDelete` preserves `TableIndexConsistent`, keeping the secondary index
    faithful to the table projection. -/
theorem index_maint_insert_delete_consistent
    (spec : IndexSpec) (rows : List (Int × Row)) (entries : IndexState)
    (rowid : Int) (row : Row)
    (hCons : TableIndexConsistent spec rows entries) :
    TableIndexConsistent spec (maintInsert spec rows entries rowid row).1
      (maintInsert spec rows entries rowid row).2 ∧
    TableIndexConsistent spec (maintDelete rows entries rowid).1
      (maintDelete rows entries rowid).2 :=
  ⟨maintInsert_consistent spec rows entries rowid row hCons,
   maintDelete_consistent spec rows entries rowid hCons⟩

/-- SQLite3 `NULL` non-conflict lemma: any row with at least one `NULL` indexed
    column never triggers a `UNIQUE` violation. -/
theorem unique_allows_multiple_nulls
    (spec : IndexSpec) (entries : IndexState) (cols : List SqlValue) (rowid : Int)
    (hNull : hasNullValue cols = true) :
    violatesUnique spec entries cols rowid = false := by
  simp [violatesUnique, hNull]

/-- **Theorem 3:** A `UNIQUE` constraint violation during a multi-row `INSERT`
    statement rolls back BOTH the table and all secondary indexes atomically to
    the exact pre-statement snapshot, and rolls back `TxMachine` cleanly. -/
theorem unique_violation_rolls_back_atomically
    (st : IndexedDbState) (batch : List (Int × Row))
    (hFail : applyInsertBatch st.tableRows st.indexes batch = none) :
    let res := execBatchInsertStmt st batch
    res.2 = false ∧
    res.1.tableRows = st.tableRows ∧
    res.1.indexes = st.indexes ∧
    (st.tx.state = .autoWriteTx →
      res.1.tx.state = .idle ∧ res.1.tx.workingEpoch = st.tx.committedEpoch) ∧
    (∀ snap, st.tx.state = .explicitWriteTx → st.tx.stmtSnapshot = some snap →
      res.1.tx.state = .explicitWriteTx ∧
      res.1.tx.workingEpoch = snap ∧
      res.1.tx.stmtSnapshot = none) := by
  simp only [execBatchInsertStmt, hFail]
  refine ⟨trivial, trivial, trivial, ?_, ?_⟩
  · intro hAuto
    simp [step, hAuto]
  · intro snap hExp hSnap
    simp [step, hExp, hSnap]

end VSqlite.Proofs.Sql
