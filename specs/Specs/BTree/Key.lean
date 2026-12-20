/-
  Human-owned formal specification of SQLite3 B-tree key comparators:
  - Signed 64-bit `RowId` comparator (`compareRowid`)
  - Exact SQLite3 storage-class and numeric-value comparator (`compareValueBinary`)
  - Lexicographical SQLite3 record-key comparator (`compareRecordBinary`)
  - `LawfulTotalOrder` contract (total preorder laws on `Ordering`)

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.Record

namespace VSqlite.Specs.BTree

open VSqlite.Specs.Record

/-- A lawful total preorder comparator returning `Ordering` (reflexive, symmetric,
    transitive on `.lt` and `.eq`, and compatible between `.lt` and `.eq`). -/
structure LawfulTotalOrder {α : Type} (cmp : α → α → Ordering) : Prop where
  refl : ∀ a, cmp a a = .eq
  symm : ∀ a b, cmp a b = (cmp b a).swap
  trans_lt : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  trans_eq : ∀ a b c, cmp a b = .eq → cmp b c = .eq → cmp a c = .eq
  lt_of_lt_of_eq : ∀ a b c, cmp a b = .lt → cmp b c = .eq → cmp a c = .lt
  lt_of_eq_of_lt : ∀ a b c, cmp a b = .eq → cmp b c = .lt → cmp a c = .lt

/-- Signed SQLite3 table rowid key. -/
abbrev RowId := Int

/-- Raw materialized payload bytes of a table leaf cell. -/
abbrev Payload := List UInt8

/-- Full SQLite3 index record key (indexed columns followed by rowid suffix). -/
abbrev IndexKey := List Value

/-- Signed `rowid` comparator. -/
def compareRowid (a b : RowId) : Ordering :=
  compare a b

/-- Lexicographical unsigned byte-list comparison (`BINARY` / `memcmp`). -/
def compareBytesLex : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match compare a b with
      | .eq => compareBytesLex as bs
      | ord => ord

/-- Extended exact numeric value scaled by `2^1074` so every `Int` and every finite
    IEEE-754 binary64 value maps injectively (modulo numeric equality) into `Int`. -/
inductive ExtNum where
  | negInf
  | finite (scaled : Int)
  | posInf
  deriving DecidableEq, Repr

/-- Exact comparison on extended scaled numbers. -/
def compareExtNum : ExtNum → ExtNum → Ordering
  | .negInf, .negInf => .eq
  | .negInf, _ => .lt
  | _, .negInf => .gt
  | .posInf, .posInf => .eq
  | .posInf, _ => .gt
  | _, .posInf => .lt
  | .finite a, .finite b => compare a b

/-- Semantic SQLite3 value in canonical storage-class order:
    `NULL < NUMERIC (INT/REAL) < TEXT < BLOB`. -/
inductive SemValue where
  | null
  | num (x : ExtNum)
  | text (bytes : List UInt8)
  | blob (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- Maps any `Record.Value` into its canonical semantic `SemValue`.
    IEEE-754 NaN maps to `.null` matching SQLite3's storage-class semantics. -/
def semValue : Value → SemValue
  | .null => .null
  | .integer bits =>
      .num (.finite (signedBits bits * (2 ^ 1074 : Int)))
  | .real bits =>
      let sign := (bits >>> 63) &&& 1
      let exp := ((bits >>> 52) &&& 0x7ff).toNat
      let frac := (bits &&& 0x000fffffffffffff).toNat
      if exp = 0x7ff then
        if frac ≠ 0 then .null
        else if sign = 1 then .num .negInf
        else .num .posInf
      else if exp = 0 then
        let mag : Int := (frac : Int)
        .num (.finite (if sign = 1 then -mag else mag))
      else
        let mantissa : Int := ((2 ^ 52 + frac : Nat) : Int)
        let mag : Int := mantissa * (2 ^ (exp - 1) : Int)
        .num (.finite (if sign = 1 then -mag else mag))
  | .text bytes => .text bytes
  | .blob bytes => .blob bytes

/-- Canonical storage-class comparator on `SemValue`. -/
def compareSemValue : SemValue → SemValue → Ordering
  | .null, .null => .eq
  | .null, _ => .lt
  | _, .null => .gt
  | .num a, .num b => compareExtNum a b
  | .num _, .text _ => .lt
  | .num _, .blob _ => .lt
  | .text _, .num _ => .gt
  | .blob _, .num _ => .gt
  | .text a, .text b => compareBytesLex a b
  | .text _, .blob _ => .lt
  | .blob _, .text _ => .gt
  | .blob a, .blob b => compareBytesLex a b

/-- SQLite3 `BINARY` value comparator (`NULL < INT/REAL < TEXT < BLOB`). -/
def compareValueBinary (a b : Value) : Ordering :=
  compareSemValue (semValue a) (semValue b)

/-- Lexicographical comparator lifted from an element comparator `cmp`. -/
def compareListLex {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match cmp a b with
      | .eq => compareListLex cmp as bs
      | ord => ord

/-- SQLite3 `BINARY` record-key comparator over full index records. -/
def compareRecordBinary (a b : IndexKey) : Ordering :=
  compareListLex compareValueBinary a b

end VSqlite.Specs.BTree
