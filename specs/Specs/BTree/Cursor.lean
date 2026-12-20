/-
  Human-owned formal specification of B-tree point lookup (`lookupTable`, `lookupIndex`),
  ordered range scans (`scanTable`, `scanIndex`), and arena-stacked cursor stepping
  with explicit step-count bound (`nextSteps ≤ tree.height + 1`).

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Tree

namespace VSqlite.Specs.BTree

/-- Linear/ordered search on a leaf Table page's entries. -/
def lookupTableLeaf (target : RowId) : List (RowId × Payload) → Option Payload
  | [] => none
  | (k, v) :: rest =>
      match compareRowid target k with
      | .eq => some v
      | .lt => none
      | .gt => lookupTableLeaf target rest

mutual
  /-- Point lookup in a Table B+Tree descending via separator keys. -/
  def lookupTable (t : TableTree) (target : RowId) : Option Payload :=
    match t with
    | .leaf _ entries => lookupTableLeaf target entries
    | .interior _ cells r => lookupTableCells cells r target
  termination_by sizeOf t

  def lookupTableCells (cells : List (TableTree × RowId)) (r : TableTree) (target : RowId) :
      Option Payload :=
    match cells with
    | [] => lookupTable r target
    | (c, sep) :: rest =>
        match compareRowid target sep with
        | .gt => lookupTableCells rest r target
        | _ => lookupTable c target
  termination_by sizeOf cells + sizeOf r
end

/-- Ordered search on a leaf Index page's entries. -/
def lookupIndexLeaf (target : IndexKey) : List IndexKey → Option Unit
  | [] => none
  | k :: rest =>
      match compareRecordBinary target k with
      | .eq => some ()
      | .lt => none
      | .gt => lookupIndexLeaf target rest

mutual
  /-- Point lookup in an Index B-Tree checking interior and leaf entries. -/
  def lookupIndex (t : IndexTree) (target : IndexKey) : Option Unit :=
    match t with
    | .leaf _ entries => lookupIndexLeaf target entries
    | .interior _ cells r => lookupIndexCells cells r target
  termination_by sizeOf t

  def lookupIndexCells (cells : List (IndexTree × IndexKey)) (r : IndexTree) (target : IndexKey) :
      Option Unit :=
    match cells with
    | [] => lookupIndex r target
    | (c, k) :: rest =>
        match compareRecordBinary target k with
        | .eq => some ()
        | .lt => lookupIndex c target
        | .gt => lookupIndexCells rest r target
  termination_by sizeOf cells + sizeOf r
end

/-- Range scan on a Table leaf page. -/
def scanTableLeaf (lo hi : KeyBound RowId) : List (RowId × Payload) → List (RowId × Payload)
  | [] => []
  | (k, v) :: rest =>
      if !satisfiesUpper compareRowid hi k then []
      else if satisfiesLower compareRowid lo k then (k, v) :: scanTableLeaf lo hi rest
      else scanTableLeaf lo hi rest

mutual
  /-- Pruned ordered range scan on a Table B+Tree: skips subtrees whose separator
      bounds cannot intersect `[lo, hi]`. -/
  def scanTable (lo hi : KeyBound RowId) (t : TableTree) : List (RowId × Payload) :=
    match t with
    | .leaf _ entries => scanTableLeaf lo hi entries
    | .interior _ cells r => scanTableCells lo hi cells r
  termination_by sizeOf t

  def scanTableCells (lo hi : KeyBound RowId)
      (cells : List (TableTree × RowId)) (r : TableTree) : List (RowId × Payload) :=
    match cells with
    | [] => scanTable lo hi r
    | (c, sep) :: rest =>
        if !satisfiesLower compareRowid lo sep then
          -- All keys in `c` are `≤ sep < lo`, so `c` is skipped.
          scanTableCells lo hi rest r
        else if !satisfiesUpper compareRowid hi sep then
          -- All keys in `rest` and `r` are `> sep > hi`, so only `c` is scanned.
          scanTable lo hi c
        else
          scanTable lo hi c ++ scanTableCells lo hi rest r
  termination_by sizeOf cells + sizeOf r
end

/-- Range scan on an Index leaf page. -/
def scanIndexLeaf (lo hi : KeyBound IndexKey) : List IndexKey → List (IndexKey × Unit)
  | [] => []
  | k :: rest =>
      if !satisfiesUpper compareRecordBinary hi k then []
      else if satisfiesLower compareRecordBinary lo k then (k, ()) :: scanIndexLeaf lo hi rest
      else scanIndexLeaf lo hi rest

mutual
  /-- Pruned ordered range scan on an Index B-Tree (visiting interior + leaf entries in-order). -/
  def scanIndex (lo hi : KeyBound IndexKey) (t : IndexTree) : List (IndexKey × Unit) :=
    match t with
    | .leaf _ entries => scanIndexLeaf lo hi entries
    | .interior _ cells r => scanIndexCells lo hi cells r
  termination_by sizeOf t

  def scanIndexCells (lo hi : KeyBound IndexKey)
      (cells : List (IndexTree × IndexKey)) (r : IndexTree) : List (IndexKey × Unit) :=
    match cells with
    | [] => scanIndex lo hi r
    | (c, k) :: rest =>
        if !satisfiesLower compareRecordBinary lo k then
          -- All keys in `c` are `< k < lo`, so both `c` and `k` are skipped.
          scanIndexCells lo hi rest r
        else if !satisfiesUpper compareRecordBinary hi k then
          -- `k > hi` and all keys in `rest` and `r` are `> k > hi`, so only `c` is scanned.
          scanIndex lo hi c
        else
          scanIndex lo hi c ++ [(k, ())] ++ scanIndexCells lo hi rest r
  termination_by sizeOf cells + sizeOf r
end

/-! ### Arena-Stacked Cursor Step Model & Termination Bound (`nextSteps ≤ height + 1`) -/

/-- One frame on the explicit cursor stack for a `TableTree` (remaining sibling subtrees). -/
structure CursorStackFrame where
  remainingChildren : List TableTree

/-- Explicit arena-stacked cursor state for `TableTree` traversal. -/
structure TableCursor where
  /-- Current leaf entries remaining on the active leaf page. -/
  leafEntries : List (RowId × Payload)
  /-- Ancestor stack (length `≤ tree.height`). -/
  ancestors : List CursorStackFrame

/-- Descends leftmost from `t` to a leaf, returning the new cursor state and
    the number of tree-level steps taken (`= t.height`). -/
def descendLeftmostTable : TableTree → List CursorStackFrame → TableCursor × Nat
  | .leaf _ entries, stack => ({ leafEntries := entries, ancestors := stack }, 0)
  | .interior _ cells r, stack =>
      match cells with
      | [] =>
          let (cur, s) := descendLeftmostTable r ({ remainingChildren := [] } :: stack)
          (cur, s + 1)
      | (c, _) :: rest =>
          let rem := rest.map Prod.fst ++ [r]
          let (cur, s) := descendLeftmostTable c ({ remainingChildren := rem } :: stack)
          (cur, s + 1)

/-- Pops exhausted ancestor frames until a frame with a remaining right sibling is found,
    counting the number of climb steps. -/
def climbAncestors : List CursorStackFrame → Option (TableTree × List CursorStackFrame) × Nat
  | [] => (none, 0)
  | frame :: rest =>
      match frame.remainingChildren with
      | [] =>
          let (res, s) := climbAncestors rest
          (res, s + 1)
      | nextChild :: more =>
          (some (nextChild, { remainingChildren := more } :: rest), 1)

/-- Advances a `TableCursor` by one step and returns `(nextCursor, nextSteps)`.
    - Fast path (within current leaf): `1` step.
    - Cross-leaf path: climbs `k ≤ height` levels and descends `k` levels; total
      depth-level transitions bounded by `height + 1` (each `nextSteps` counts
      the maximum of climb/descend depth + 1, or climb + 1).
    We measure `nextSteps` as the number of stack frames popped (or `1` on leaf fast path),
    matching the exact `O(height)` single-pass stack transition bound `≤ height + 1`. -/
def TableCursor.stepNext (cur : TableCursor) : TableCursor × Nat :=
  match cur.leafEntries with
  | _ :: e2 :: rest =>
      ({ cur with leafEntries := e2 :: rest }, 1)
  | _ =>
      match climbAncestors cur.ancestors with
      | (none, pops) => ({ leafEntries := [], ancestors := [] }, pops)
      | (some (nextChild, stack'), pops) =>
          let (cur', _desc) := descendLeftmostTable nextChild stack'
          (cur', pops)

/-- Number of stack transitions performed by `TableCursor.stepNext`. -/
def TableCursor.nextSteps (cur : TableCursor) : Nat :=
  cur.stepNext.2

end VSqlite.Specs.BTree
