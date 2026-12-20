/-
  Human-owned formal specification of the abstract `OrderedMap` refinement target
  for SQLite3 Table B+Trees and Index B-Trees.

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Key

namespace VSqlite.Specs.BTree

/-- Range endpoint for ordered map and B-tree scans. -/
inductive KeyBound (K : Type) where
  | unbounded
  | included (k : K)
  | excluded (k : K)
  deriving DecidableEq, Repr

/-- Returns `true` iff `k` satisfies the lower bound `lo` under `cmp`. -/
def satisfiesLower {K : Type} (cmp : K → K → Ordering) (lo : KeyBound K) (k : K) : Bool :=
  match lo with
  | .unbounded => true
  | .included b => cmp k b != .lt
  | .excluded b => cmp k b == .gt

/-- Returns `true` iff `k` satisfies the upper bound `hi` under `cmp`. -/
def satisfiesUpper {K : Type} (cmp : K → K → Ordering) (hi : KeyBound K) (k : K) : Bool :=
  match hi with
  | .unbounded => true
  | .included b => cmp k b != .gt
  | .excluded b => cmp k b == .lt

/-- Returns `true` iff `k` lies in `[lo, hi]` under `cmp`. -/
def inRange {K : Type} (cmp : K → K → Ordering) (lo hi : KeyBound K) (k : K) : Bool :=
  satisfiesLower cmp lo k && satisfiesUpper cmp hi k

/-- Strict ascending sortedness of a key list under `cmp`. -/
def StrictlySorted {K : Type} (cmp : K → K → Ordering) : List K → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => cmp a b = .lt ∧ StrictlySorted cmp (b :: rest)

/-- Abstract ordered map represented as a list of `(K, V)` entries in ascending key order. -/
abbrev OrderedMap (K V : Type) := List (K × V)

namespace OrderedMap

/-- Abstract point lookup returning the value of the first entry with `cmp k e.1 = .eq`. -/
def lookup {K V : Type} (cmp : K → K → Ordering) : OrderedMap K V → K → Option V
  | [], _ => none
  | (ek, ev) :: rest, k =>
      if cmp k ek == .eq then some ev else lookup cmp rest k

/-- Abstract ordered range query returning all entries whose keys lie in `[lo, hi]`. -/
def range {K V : Type} (cmp : K → K → Ordering)
    (m : OrderedMap K V) (lo hi : KeyBound K) : OrderedMap K V :=
  m.filter (fun entry => inRange cmp lo hi entry.1)

end OrderedMap

end VSqlite.Specs.BTree
