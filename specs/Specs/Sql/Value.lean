/-
  Human-owned formal specification of SQLite3 dynamic values, type affinity,
  Kleene 3-valued logic (`TriBool`), and total storage-class value comparison
  (`compareValue`).

  Mirrors `crates/vsqlite-sql/src/value.rs` and bridges directly to
  `Specs.BTree.Key.SemValue` and `LawfulTotalOrder`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Key

namespace VSqlite.Specs.Sql

open VSqlite.Specs.BTree

/-- SQLite3 dynamic SQL value (`NULL`, `INTEGER`, `REAL` IEEE-754 bits, `TEXT`, `BLOB`). -/
inductive SqlValue where
  | null
  | integer (v : Int)
  | real (bits : UInt64)
  | text (bytes : List UInt8)
  | blob (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- SQLite3 column type affinity. -/
inductive Affinity where
  | integer
  | text
  | blob
  | real
  | numeric
  deriving DecidableEq, Repr

/-- Maps a `SqlValue` into its canonical `SemValue` (`NULL < INT/REAL < TEXT < BLOB`),
    treating IEEE-754 NaN as `.null` and scaling integers/reals by `2^1074` identically
    to `VSqlite.Specs.BTree.semValue`. -/
def semSqlValue : SqlValue → SemValue
  | .null => .null
  | .integer i => .num (.finite (i * (2 ^ 1074 : Int)))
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

/-- Total SQLite3 storage-class value comparator (`NULL < INT/REAL < TEXT < BLOB`). -/
def compareValue (a b : SqlValue) : Ordering :=
  compareSemValue (semSqlValue a) (semSqlValue b)

/-- Kleene 3-valued logic (`TRUE`, `FALSE`, `UNKNOWN` / `NULL`). -/
inductive TriBool where
  | tTrue
  | tFalse
  | tUnknown
  deriving DecidableEq, Repr

/-- Lifts a classical `Bool` into `TriBool`. -/
def TriBool.ofBool : Bool → TriBool
  | true => .tTrue
  | false => .tFalse

/-- Kleene 3-valued logical `NOT`. -/
def triNot : TriBool → TriBool
  | .tTrue => .tFalse
  | .tFalse => .tTrue
  | .tUnknown => .tUnknown

/-- Kleene 3-valued logical `AND`. -/
def triAnd : TriBool → TriBool → TriBool
  | .tFalse, _ => .tFalse
  | _, .tFalse => .tFalse
  | .tTrue, .tTrue => .tTrue
  | _, _ => .tUnknown

/-- Kleene 3-valued logical `OR`. -/
def triOr : TriBool → TriBool → TriBool
  | .tTrue, _ => .tTrue
  | _, .tTrue => .tTrue
  | .tFalse, .tFalse => .tFalse
  | _, _ => .tUnknown

/-- Bundle of Kleene 3-valued logic algebraic soundness laws:
    commutativity, associativity, identity, annihilation, idempotence,
    absorption, double negation, De Morgan's laws, and agreement with
    classical Boolean algebra on `TriBool.ofBool`. -/
def Kleene3VLSound : Prop :=
  (∀ a b, triAnd a b = triAnd b a) ∧
  (∀ a b, triOr a b = triOr b a) ∧
  (∀ a b c, triAnd (triAnd a b) c = triAnd a (triAnd b c)) ∧
  (∀ a b c, triOr (triOr a b) c = triOr a (triOr b c)) ∧
  (∀ a, triAnd a .tTrue = a ∧ triAnd a .tFalse = .tFalse) ∧
  (∀ a, triOr a .tFalse = a ∧ triOr a .tTrue = .tTrue) ∧
  (∀ a, triAnd a a = a ∧ triOr a a = a) ∧
  (∀ a b, triAnd a (triOr a b) = a ∧ triOr a (triAnd a b) = a) ∧
  (∀ a, triNot (triNot a) = a) ∧
  (∀ a b, triNot (triAnd a b) = triOr (triNot a) (triNot b)) ∧
  (∀ a b, triNot (triOr a b) = triAnd (triNot a) (triNot b)) ∧
  (∀ p q : Bool,
    triNot (TriBool.ofBool p) = TriBool.ofBool (!p) ∧
    triAnd (TriBool.ofBool p) (TriBool.ofBool q) = TriBool.ofBool (p && q) ∧
    triOr (TriBool.ofBool p) (TriBool.ofBool q) = TriBool.ofBool (p || q))

end VSqlite.Specs.Sql
