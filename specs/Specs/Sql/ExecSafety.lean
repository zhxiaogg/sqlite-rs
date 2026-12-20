/-
  Human-owned formal specification of Phase 3.2 MVP Typed Relational Executor
  safety properties:
  1. Schema & catalog consistency preservation across queries, DML, and DDL.
  2. Cardinality bounds for `LIMIT`/`OFFSET` and length preservation for `ORDER BY` sort.
  3. Transaction write-guard enforcement and atomic statement rollback on error.

  Imports `Specs.Sql.TxState` and `Specs.Sql.Value` without weakening either spec.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.Sql.TxState
import Specs.Sql.Value

namespace VSqlite.Specs.Sql

/-- A typed relational row of SQLite dynamic values. -/
abbrev Row := List SqlValue

/-- Minimal table schema metadata tracked by the relational executor. -/
structure TableSchema where
  name : String
  colCount : Nat
  rootpage : Nat
  deriving DecidableEq, Repr

/-- Materialized table state (schema plus `(rowid, row)` pairs). -/
structure TableState where
  schema : TableSchema
  rows : List (Int × Row)
  deriving DecidableEq, Repr

/-- Database catalog modeled as a list of tables. -/
abbrev CatalogState := List TableState

/-- A single table is valid iff its column count and rootpage are positive and
    every stored row matches the table's declared column arity. -/
def TableArityValid (t : TableState) : Prop :=
  t.schema.colCount > 0 ∧
  t.schema.rootpage > 0 ∧
  ∀ r ∈ t.rows, r.2.length = t.schema.colCount

/-- A catalog is consistent iff every table satisfies `TableArityValid` and all
    table names are unique. -/
def CatalogConsistent (cat : CatalogState) : Prop :=
  (∀ t ∈ cat, TableArityValid t) ∧
  (cat.map (fun t => t.schema.name)).Nodup

/-- `LIMIT` / `OFFSET` relational operator on a materialized row stream. -/
def applyLimit (limit offset : Nat) (rows : List Row) : List Row :=
  (rows.drop offset).take limit

/-- Helper inserting a single row into an already-sorted list using comparator `le`. -/
def insertSorted (le : Row → Row → Bool) (x : Row) : List Row → List Row
  | [] => [x]
  | y :: ys =>
      if le x y then x :: y :: ys
      else y :: insertSorted le x ys

/-- Total, length-preserving `ORDER BY` sort operator on a materialized row stream. -/
def applySort (le : Row → Row → Bool) : List Row → List Row
  | [] => []
  | x :: xs => insertSorted le x (applySort le xs)

/-- Checks whether a table with `name` exists in `cat`. -/
def hasTable (cat : CatalogState) (name : String) : Bool :=
  cat.any (fun t => t.schema.name == name)

/-- Looks up a table by name in `cat`. -/
def findTable (cat : CatalogState) (name : String) : Option TableState :=
  cat.find? (fun t => t.schema.name == name)

/-- Replaces or appends `(rowid, row)` in a table's row list. -/
def upsertRow (rows : List (Int × Row)) (rowid : Int) (row : Row) : List (Int × Row) :=
  (rowid, row) :: rows.filter (fun r => r.1 != rowid)

/-- Deletes `rowid` from a table's row list. -/
def removeRow (rows : List (Int × Row)) (rowid : Int) : List (Int × Row) :=
  rows.filter (fun r => r.1 != rowid)

/-- Updates the matching table in `cat` by applying `f` to its rows (leaving schema intact). -/
def updateTableRows (cat : CatalogState) (name : String)
    (f : List (Int × Row) → List (Int × Row)) : CatalogState :=
  cat.map (fun t =>
    if t.schema.name == name then { t with rows := f t.rows } else t)

/-- Drops the table with `name` from `cat`. -/
def dropTableByName (cat : CatalogState) (name : String) : CatalogState :=
  cat.filter (fun t => t.schema.name != name)

/-- Combined connection execution state pairing `TxMachine` with catalog snapshots. -/
structure ExecState where
  tx : TxMachine
  catalog : CatalogState
  committedCatalog : CatalogState
  stmtCatalogSnapshot : Option CatalogState
  deriving DecidableEq, Repr

/-- High-level SQL executor actions modeled for safety verification. -/
inductive ExecAction where
  | select (tbl : String)
  | insertRow (tbl : String) (rowid : Int) (row : Row)
  | updateRow (tbl : String) (rowid : Int) (row : Row)
  | deleteRow (tbl : String) (rowid : Int)
  | createTable (name : String) (colCount rootpage : Nat)
  | dropTable (name : String)
  | rollbackStmtOnError
  deriving DecidableEq, Repr

/-- Returns `true` iff `act` is a mutating DML or DDL action. -/
def ExecAction.isMutating : ExecAction → Bool
  | .select _ => false
  | .rollbackStmtOnError => false
  | _ => true

/-- Total transition relation for the MVP relational executor.
    Enforces:
    - All DML/DDL mutations pass through `step s.tx .write` (rejecting writes in `idle`/`readTx`).
    - `insertRow` and `updateRow` validate exact column arity against the target table schema.
    - `createTable` validates positive `colCount`/`rootpage` and unique table name.
    - `rollbackStmtOnError` delegates to `step s.tx .rollbackStmtOnError` and restores the
      committed catalog (in `autoWriteTx`) or statement catalog snapshot (in `explicitWriteTx`). -/
def execStep (s : ExecState) : ExecAction → Option ExecState
  | .select tbl =>
      if hasTable s.catalog tbl then some s else none
  | .insertRow tbl rowid row =>
      match step s.tx .write with
      | none => none
      | some tx' =>
          match findTable s.catalog tbl with
          | none => none
          | some t =>
              if row.length == t.schema.colCount then
                let cat' := updateTableRows s.catalog tbl (fun rs => upsertRow rs rowid row)
                some { s with tx := tx', catalog := cat' }
              else
                none
  | .updateRow tbl rowid row =>
      match step s.tx .write with
      | none => none
      | some tx' =>
          match findTable s.catalog tbl with
          | none => none
          | some t =>
              if row.length == t.schema.colCount then
                let cat' := updateTableRows s.catalog tbl (fun rs => upsertRow rs rowid row)
                some { s with tx := tx', catalog := cat' }
              else
                none
  | .deleteRow tbl rowid =>
      match step s.tx .write with
      | none => none
      | some tx' =>
          if hasTable s.catalog tbl then
            let cat' := updateTableRows s.catalog tbl (fun rs => removeRow rs rowid)
            some { s with tx := tx', catalog := cat' }
          else
            none
  | .createTable name colCount rootpage =>
      match step s.tx .write with
      | none => none
      | some tx' =>
          if colCount > 0 && rootpage > 0 && !hasTable s.catalog name then
            let newTbl : TableState :=
              { schema := { name := name, colCount := colCount, rootpage := rootpage }
                rows := [] }
            some { s with tx := tx', catalog := newTbl :: s.catalog }
          else
            none
  | .dropTable name =>
      match step s.tx .write with
      | none => none
      | some tx' =>
          if hasTable s.catalog name then
            some { s with tx := tx', catalog := dropTableByName s.catalog name }
          else
            none
  | .rollbackStmtOnError =>
      match step s.tx .rollbackStmtOnError with
      | none => none
      | some tx' =>
          match s.tx.state with
          | .autoWriteTx =>
              some { s with
                tx := tx'
                catalog := s.committedCatalog
                stmtCatalogSnapshot := none }
          | .explicitWriteTx =>
              match s.stmtCatalogSnapshot with
              | some catSnap =>
                  some { s with
                    tx := tx'
                    catalog := catSnap
                    stmtCatalogSnapshot := none }
              | none => none
          | _ => none

end VSqlite.Specs.Sql
