/-
  Human-owned formal specification of Phase 3.3 Secondary Index Maintenance:
  1. SQLite3 index key encoding `(indexed_cols..., rowid)` injectivity.
  2. Secondary index consistency with table rows across `INSERT` and `DELETE`.
  3. Atomic statement-level rollback of table + all secondary indexes on `UNIQUE`
     constraint violation (with SQLite3 `NULL` non-conflict semantics).

  Mirrors `crates/vsqlite-sql/src/exec/index.rs`, `dml.rs`, and `conn.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.Sql.TxState
import Specs.Sql.Value
import Specs.Sql.ExecSafety

namespace VSqlite.Specs.Sql

/-- SQLite3 canonical index key encoding: indexed column values followed by the
    trailing table `rowid` as `SqlValue.integer rowid`. -/
def encodeIndexKey (indexedCols : List SqlValue) (rowid : Int) : List SqlValue :=
  indexedCols ++ [SqlValue.integer rowid]

/-- Specification of a secondary index over a table's column slots. -/
structure IndexSpec where
  name : String
  colIndices : List Nat
  isUnique : Bool
  deriving DecidableEq, Repr

/-- Materialized secondary index state as a list of encoded index keys. -/
abbrev IndexState := List (List SqlValue)

/-- Extracts the indexed column values from a table row, padding out-of-range
    slots with `SqlValue.null`. -/
def projectIndexCols (spec : IndexSpec) (row : Row) : List SqlValue :=
  spec.colIndices.map (fun idx => row.getD idx SqlValue.null)

/-- Computes the canonical index key for a `(rowid, row)` pair under `spec`. -/
def rowIndexKey (spec : IndexSpec) (rowid : Int) (row : Row) : List SqlValue :=
  encodeIndexKey (projectIndexCols spec row) rowid

/-- Secondary index faithfulness invariant:
    1. Table rows have unique `rowid`s.
    2. An index key `k` is in `entries` iff it is the encoded key of some row in `rows`. -/
def TableIndexConsistent (spec : IndexSpec) (rows : List (Int × Row)) (entries : IndexState) : Prop :=
  (rows.map Prod.fst).Nodup ∧
  ∀ k, k ∈ entries ↔ ∃ r ∈ rows, k = rowIndexKey spec r.1 r.2

/-- Removes all index entries belonging to `rowid` (identified by trailing key element). -/
def removeIndexEntriesForRowid (entries : IndexState) (rowid : Int) : IndexState :=
  entries.filter (fun k => k.getLast? != some (SqlValue.integer rowid))

/-- Maintains a `(tableRows, indexEntries)` pair on `INSERT` / upsert of `(rowid, row)`. -/
def maintInsert (spec : IndexSpec) (rows : List (Int × Row)) (entries : IndexState)
    (rowid : Int) (row : Row) : List (Int × Row) × IndexState :=
  let rows' := upsertRow rows rowid row
  let entries' := rowIndexKey spec rowid row :: removeIndexEntriesForRowid entries rowid
  (rows', entries')

/-- Maintains a `(tableRows, indexEntries)` pair on `DELETE` of `rowid`. -/
def maintDelete (rows : List (Int × Row)) (entries : IndexState)
    (rowid : Int) : List (Int × Row) × IndexState :=
  (removeRow rows rowid, removeIndexEntriesForRowid entries rowid)

/-- Returns `true` iff any value in `cols` is `SqlValue.null`. -/
def hasNullValue (cols : List SqlValue) : Bool :=
  cols.any (fun v => v == SqlValue.null)

/-- SQLite3 `UNIQUE` violation predicate:
    - Non-unique indexes never conflict.
    - Rows with at least one `NULL` indexed column never conflict (multiple `NULL`s allowed).
    - Otherwise, conflicts iff an existing entry has the same indexed column prefix
      and a different trailing `rowid`. -/
def violatesUnique (spec : IndexSpec) (entries : IndexState)
    (cols : List SqlValue) (rowid : Int) : Bool :=
  if !spec.isUnique || hasNullValue cols then
    false
  else
    entries.any (fun k => k.dropLast == cols && k.getLast? != some (SqlValue.integer rowid))

/-- Database state pairing a table, all of its secondary indexes, and the
    verified connection transaction state machine. -/
structure IndexedDbState where
  tableRows : List (Int × Row)
  indexes : List (IndexSpec × IndexState)
  tx : TxMachine
  deriving DecidableEq, Repr

/-- Checks whether inserting `(rowid, row)` violates any `UNIQUE` index in `indexes`. -/
def anyUniqueViolation (indexes : List (IndexSpec × IndexState)) (rowid : Int) (row : Row) : Bool :=
  indexes.any (fun (spec, entries) => violatesUnique spec entries (projectIndexCols spec row) rowid)

/-- Applies a single validated `(rowid, row)` insert to the table and every secondary index. -/
def applyRowToTableAndIndexes (rows : List (Int × Row)) (indexes : List (IndexSpec × IndexState))
    (rowid : Int) (row : Row) : List (Int × Row) × List (IndexSpec × IndexState) :=
  let rows' := upsertRow rows rowid row
  let indexes' := indexes.map (fun (spec, entries) =>
    (spec, rowIndexKey spec rowid row :: removeIndexEntriesForRowid entries rowid))
  (rows', indexes')

/-- Recursively applies a multi-row `INSERT` batch, returning `none` on the first
    `UNIQUE` constraint violation and `some (rows', indexes')` if all rows succeed. -/
def applyInsertBatch (rows : List (Int × Row)) (indexes : List (IndexSpec × IndexState)) :
    List (Int × Row) → Option (List (Int × Row) × List (IndexSpec × IndexState))
  | [] => some (rows, indexes)
  | (rowid, row) :: rest =>
      if anyUniqueViolation indexes rowid row then
        none
      else
        let (rows', indexes') := applyRowToTableAndIndexes rows indexes rowid row
        applyInsertBatch rows' indexes' rest

/-- Executes a multi-row `INSERT` statement atomically with statement-level rollback
    on `UNIQUE` violation, returning `(newState, committed)`. -/
def execBatchInsertStmt (st : IndexedDbState) (batch : List (Int × Row)) :
    IndexedDbState × Bool :=
  match applyInsertBatch st.tableRows st.indexes batch with
  | some (rows', indexes') =>
      match step st.tx .commitStmt with
      | some tx' => ({ tableRows := rows', indexes := indexes', tx := tx' }, true)
      | none => (st, false)
  | none =>
      let tx' := (step st.tx .rollbackStmtOnError).getD st.tx
      ({ tableRows := st.tableRows, indexes := st.indexes, tx := tx' }, false)

end VSqlite.Specs.Sql
