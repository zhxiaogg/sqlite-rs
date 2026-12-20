/-
  Human-owned formal specification of SQLite3 Table B+Tree (`0x05`/`0x0D`) and
  Index B-Tree (`0x02`/`0x0A`) insertion, cascading splits, root growth,
  overflow ownership disjointness, and rollback error atomicity (Phase 2.5).

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Tree
import Specs.BTree.Ownership

namespace VSqlite.Specs.BTree

/-! ### 1. Abstract `OrderedMap.insert` -/

namespace OrderedMap

/-- Abstract key-ordered insertion/replacement into an `OrderedMap` under `cmp`. -/
def insert {K V : Type} (cmp : K → K → Ordering) (k : K) (v : V) :
    OrderedMap K V → OrderedMap K V
  | [] => [(k, v)]
  | (ek, ev) :: rest =>
      match cmp k ek with
      | .lt => (k, v) :: (ek, ev) :: rest
      | .eq => (k, v) :: rest
      | .gt => (ek, ev) :: insert cmp k v rest

end OrderedMap

/-! ### 2. Structural Invariants (`BalancedLeaves`, `AcyclicTree`, `DisjointOverflow`) -/

mutual
  /-- Uniform leaf-depth predicate for `TableTree`: every leaf lies at exact depth `h`. -/
  def TableBalancedLeaves : Nat → TableTree → Prop
    | 0, .leaf _ _ => True
    | _ + 1, .leaf _ _ => False
    | 0, .interior _ _ _ => False
    | h + 1, .interior _ cells r => TableCellsBalanced h cells ∧ TableBalancedLeaves h r

  def TableCellsBalanced (h : Nat) : List (TableTree × RowId) → Prop
    | [] => True
    | (c, _) :: rest => TableBalancedLeaves h c ∧ TableCellsBalanced h rest
end

mutual
  /-- Uniform leaf-depth predicate for `IndexTree`: every leaf lies at exact depth `h`. -/
  def IndexBalancedLeaves : Nat → IndexTree → Prop
    | 0, .leaf _ _ => True
    | _ + 1, .leaf _ _ => False
    | 0, .interior _ _ _ => False
    | h + 1, .interior _ cells r => IndexCellsBalanced h cells ∧ IndexBalancedLeaves h r

  def IndexCellsBalanced (h : Nat) : List (IndexTree × IndexKey) → Prop
    | [] => True
    | (c, _) :: rest => IndexBalancedLeaves h c ∧ IndexCellsBalanced h rest
end

/-- Acyclicity / tree-ownership predicate: all B-tree node page IDs are distinct. -/
def AcyclicTable (t : TableTree) : Prop := t.pages.Nodup

/-- Acyclicity / tree-ownership predicate for Index B-Trees. -/
def AcyclicIndex (t : IndexTree) : Prop := t.pages.Nodup

/-- Flattens all overflow page IDs across a list of `(key, overflowPages)` bindings. -/
def allOverflowPages {K : Type} : List (K × List Nat) → List Nat
  | [] => []
  | (_, ps) :: rest => ps ++ allOverflowPages rest

/-- Overflow page disjointness invariant: all overflow page IDs across all entries
    are duplicate-free (hence pairwise disjoint across chains), disjoint from all
    B-tree node pages `treePages`, and contained in `reserved`. -/
def DisjointOverflow {K : Type} (treePages reserved : List Nat)
    (ov : List (K × List Nat)) : Prop :=
  let ovPages := allOverflowPages ov
  ovPages.Nodup ∧
  Disjoint treePages ovPages ∧
  (∀ p, p ∈ ovPages → p ∈ reserved)

/-! ### 3. Page Allocation & Root-ID Preservation Helpers -/

/-- Allocates one physical page from `st`: pops the head of `st.free` if non-empty,
    otherwise extends `pageCount` by 1 (`ownAllocFresh`). -/
def allocPageOwn (st : OwnershipState) : OwnershipState × Nat :=
  match st.free with
  | p :: _ => (ownAllocFromFree st p, p)
  | [] => ownAllocFresh st

/-- Replaces the root page ID of a `TableTree` (used on root splits to preserve
    the original root page ID at the new interior root). -/
def reRootTable (t : TableTree) (newPage : Nat) : TableTree :=
  match t with
  | .leaf _ entries => .leaf newPage entries
  | .interior _ cells r => .interior newPage cells r

/-- Replaces the root page ID of an `IndexTree`. -/
def reRootIndex (t : IndexTree) (newPage : Nat) : IndexTree :=
  match t with
  | .leaf _ entries => .leaf newPage entries
  | .interior _ cells r => .interior newPage cells r

/-! ### 4. Table B+Tree Insertion, Cascading Splits & Root Growth -/

/-- Result of inserting into a `TableTree` subtree. -/
inductive TableInsertRes where
  | same (tree : TableTree) (st : OwnershipState)
  | split (left : TableTree) (sep : RowId) (right : TableTree) (st : OwnershipState)

/-- Splits a non-empty list of Table leaf entries at `mid`, returning `(left, sep, right)`
    where `sep` is the maximum key of `left` (which remains in `left`). -/
def splitTableLeafEntries (entries : List (RowId × Payload)) (mid : Nat) :
    List (RowId × Payload) × RowId × List (RowId × Payload) :=
  let left := entries.take mid
  let right := entries.drop mid
  let sep := (left.getLastD (0, [])).1
  (left, sep, right)

/-- Splits a Table interior cell list at `mid`, promoting the `mid`-th separator upward
    and assigning its left child as the rightmost child of the left interior page. -/
def splitTableInteriorCells (pL pR : Nat) (cells : List (TableTree × RowId))
    (right : TableTree) (mid : Nat) : TableTree × RowId × TableTree :=
  let leftCells := cells.take mid
  match cells.drop mid with
  | (midChild, sep) :: rightCells =>
      (.interior pL leftCells midChild, sep, .interior pR rightCells right)
  | [] =>
      (.interior pL leftCells right, 0, .interior pR [] right)

/-- Inserts `(k, v)` into a Table leaf, splitting if `entries'.length > cap`. -/
def insertTableLeaf (cap : Nat) (p : Nat) (entries : List (RowId × Payload))
    (st : OwnershipState) (k : RowId) (v : Payload) : TableInsertRes :=
  let entries' := OrderedMap.insert compareRowid k v entries
  if entries'.length ≤ cap then
    .same (.leaf p entries') st
  else
    let mid := entries'.length / 2
    let (left, sep, right) := splitTableLeafEntries entries' mid
    let (st', pR) := allocPageOwn st
    .split (.leaf p left) sep (.leaf pR right) st'

mutual
  /-- Recursive descent + bottom-up cascading split for `TableTree` insertion. -/
  def insertTableGo (cap : Nat) (t : TableTree) (st : OwnershipState) (k : RowId) (v : Payload) :
      TableInsertRes :=
    match t with
    | .leaf p entries => insertTableLeaf cap p entries st k v
    | .interior p cells r =>
        let (cells', r', st') := insertTableCells cap cells r st k v
        if cells'.length ≤ cap then
          .same (.interior p cells' r') st'
        else
          let mid := cells'.length / 2
          let (st'', pR) := allocPageOwn st'
          let (lTree, sep, rTree) := splitTableInteriorCells p pR cells' r' mid
          .split lTree sep rTree st''
  termination_by sizeOf t

  /-- Inserts into the unique child of a Table interior node whose range covers `k`,
      splicing any split child `(l, sep, r)` into the parent's cell list. -/
  def insertTableCells (cap : Nat) (cells : List (TableTree × RowId)) (r : TableTree)
      (st : OwnershipState) (k : RowId) (v : Payload) :
      List (TableTree × RowId) × TableTree × OwnershipState :=
    match cells with
    | [] =>
        match insertTableGo cap r st k v with
        | .same r' st' => ([], r', st')
        | .split l sep r' st' => ([(l, sep)], r', st')
    | (c, ck) :: rest =>
        if compareRowid k ck != .gt then
          match insertTableGo cap c st k v with
          | .same c' st' => ((c', ck) :: rest, r, st')
          | .split l sep r' st' => ((l, sep) :: (r', ck) :: rest, r, st')
        else
          let (rest', r', st') := insertTableCells cap rest r st k v
          ((c, ck) :: rest', r', st')
  termination_by sizeOf cells + sizeOf r
end

/-- Top-level Table B+Tree insertion. When the root splits, allocates a fresh page for
    the left child and preserves `t.rootPage` at the new interior root (`rootSplit = true`). -/
def insertTable (cap : Nat) (t : TableTree) (st : OwnershipState) (k : RowId) (v : Payload) :
    TableTree × OwnershipState × Bool :=
  match insertTableGo cap t st k v with
  | .same t' st' => (t', st', false)
  | .split l sep r st' =>
      let (st'', pL) := allocPageOwn st'
      (.interior t.rootPage [(reRootTable l pL, sep)] r, st'', true)

/-! ### 5. Index B-Tree Insertion, Cascading Splits & Root Growth -/

/-- Result of inserting into an `IndexTree` subtree. -/
inductive IndexInsertRes where
  | same (tree : IndexTree) (st : OwnershipState)
  | split (left : IndexTree) (sep : IndexKey) (right : IndexTree) (st : OwnershipState)

/-- Key-ordered insertion/replacement into an Index leaf key list. -/
def insertIndexKey (k : IndexKey) : List IndexKey → List IndexKey
  | [] => [k]
  | ek :: rest =>
      match compareRecordBinary k ek with
      | .lt => k :: ek :: rest
      | .eq => k :: rest
      | .gt => ek :: insertIndexKey k rest

/-- Splits an Index leaf key list at `mid`, removing and promoting `entries[mid]` upward. -/
def splitIndexLeafEntries (entries : List IndexKey) (mid : Nat) :
    List IndexKey × IndexKey × List IndexKey :=
  let left := entries.take mid
  match entries.drop mid with
  | sep :: right => (left, sep, right)
  | [] => (left, [], [])

/-- Splits an Index interior cell list at `mid`, promoting the `mid`-th entry upward. -/
def splitIndexInteriorCells (pL pR : Nat) (cells : List (IndexTree × IndexKey))
    (right : IndexTree) (mid : Nat) : IndexTree × IndexKey × IndexTree :=
  let leftCells := cells.take mid
  match cells.drop mid with
  | (midChild, sep) :: rightCells =>
      (.interior pL leftCells midChild, sep, .interior pR rightCells right)
  | [] =>
      (.interior pL leftCells right, [], .interior pR [] right)

/-- Inserts `k` into an Index leaf, splitting if `entries'.length > cap`. -/
def insertIndexLeaf (cap : Nat) (p : Nat) (entries : List IndexKey)
    (st : OwnershipState) (k : IndexKey) : IndexInsertRes :=
  let entries' := insertIndexKey k entries
  if entries'.length ≤ cap then
    .same (.leaf p entries') st
  else
    let mid := entries'.length / 2
    let (left, sep, right) := splitIndexLeafEntries entries' mid
    let (st', pR) := allocPageOwn st
    .split (.leaf p left) sep (.leaf pR right) st'

mutual
  /-- Recursive descent + bottom-up cascading split for `IndexTree` insertion. -/
  def insertIndexGo (cap : Nat) (t : IndexTree) (st : OwnershipState) (k : IndexKey) :
      IndexInsertRes :=
    match t with
    | .leaf p entries => insertIndexLeaf cap p entries st k
    | .interior p cells r =>
        let (cells', r', st') := insertIndexCells cap cells r st k
        if cells'.length ≤ cap then
          .same (.interior p cells' r') st'
        else
          let mid := cells'.length / 2
          let (st'', pR) := allocPageOwn st'
          let (lTree, sep, rTree) := splitIndexInteriorCells p pR cells' r' mid
          .split lTree sep rTree st''
  termination_by sizeOf t

  /-- Inserts into an Index interior node: replaces an equal interior key in-place,
      or descends into the unique child whose strict interval covers `k`. -/
  def insertIndexCells (cap : Nat) (cells : List (IndexTree × IndexKey)) (r : IndexTree)
      (st : OwnershipState) (k : IndexKey) :
      List (IndexTree × IndexKey) × IndexTree × OwnershipState :=
    match cells with
    | [] =>
        match insertIndexGo cap r st k with
        | .same r' st' => ([], r', st')
        | .split l sep r' st' => ([(l, sep)], r', st')
    | (c, ck) :: rest =>
        match compareRecordBinary k ck with
        | .eq => ((c, k) :: rest, r, st)
        | .lt =>
            match insertIndexGo cap c st k with
            | .same c' st' => ((c', ck) :: rest, r, st')
            | .split l sep r' st' => ((l, sep) :: (r', ck) :: rest, r, st')
        | .gt =>
            let (rest', r', st') := insertIndexCells cap rest r st k
            ((c, ck) :: rest', r', st')
  termination_by sizeOf cells + sizeOf r
end

/-- Top-level Index B-Tree insertion. Preserves `t.rootPage` on root splits. -/
def insertIndex (cap : Nat) (t : IndexTree) (st : OwnershipState) (k : IndexKey) :
    IndexTree × OwnershipState × Bool :=
  match insertIndexGo cap t st k with
  | .same t' st' => (t', st', false)
  | .split l sep r st' =>
      let (st'', pL) := allocPageOwn st'
      (.interior t.rootPage [(reRootIndex l pL, sep)] r, st'', true)

/-! ### 6. Full Structural State & Rollback Error Atomicity -/

/-- Bundled Table B+Tree state including height, page ownership, and overflow map. -/
structure TableInsertState where
  tree     : TableTree
  height   : Nat
  own      : OwnershipState
  overflow : List (RowId × List Nat)

/-- Full 6-part structural invariant for `TableInsertState`:
    `TreeInv`, `OwnershipInv`, `SortedKeys`, `BalancedLeaves`, `AcyclicTree`, `DisjointOverflow`. -/
def TableStateInv (s : TableInsertState) : Prop :=
  TableTreeInv none none s.height s.tree ∧
  OwnershipInv s.own.pageCount s.own.reserved s.own.free ∧
  (∀ p, p ∈ s.tree.pages → p ∈ s.own.reserved) ∧
  StrictlySorted compareRowid ((AbsTable s.tree).map Prod.fst) ∧
  TableBalancedLeaves s.height s.tree ∧
  AcyclicTable s.tree ∧
  DisjointOverflow s.tree.pages s.own.reserved s.overflow

/-- Bundled Index B-Tree state including height, page ownership, and overflow map. -/
structure IndexInsertState where
  tree     : IndexTree
  height   : Nat
  own      : OwnershipState
  overflow : List (IndexKey × List Nat)

/-- Full 6-part structural invariant for `IndexInsertState`. -/
def IndexStateInv (s : IndexInsertState) : Prop :=
  IndexTreeInv none none s.height s.tree ∧
  OwnershipInv s.own.pageCount s.own.reserved s.own.free ∧
  (∀ p, p ∈ s.tree.pages → p ∈ s.own.reserved) ∧
  StrictlySorted compareRecordBinary ((AbsIndex s.tree).map Prod.fst) ∧
  IndexBalancedLeaves s.height s.tree ∧
  AcyclicIndex s.tree ∧
  DisjointOverflow s.tree.pages s.own.reserved s.overflow

/-- Transactional Table insertion with rollback on corrupt/error flag (`ok = false` or `cap < 2`):
    returns `(.error (), s)` with the exact pre-state `s` on failure. -/
def insertTableAtomic (cap : Nat) (ok : Bool) (s : TableInsertState) (k : RowId) (v : Payload) :
    Except Unit (TableInsertState × Bool) × TableInsertState :=
  if !ok ∨ cap < 2 then
    (.error (), s)
  else
    let (t', own', rootSplit) := insertTable cap s.tree s.own k v
    let h' := if rootSplit then s.height + 1 else s.height
    let s' : TableInsertState := { tree := t', height := h', own := own', overflow := s.overflow }
    (.ok (s', rootSplit), s')

/-- Transactional Index insertion with rollback on corrupt/error flag. -/
def insertIndexAtomic (cap : Nat) (ok : Bool) (s : IndexInsertState) (k : IndexKey) :
    Except Unit (IndexInsertState × Bool) × IndexInsertState :=
  if !ok ∨ cap < 2 then
    (.error (), s)
  else
    let (t', own', rootSplit) := insertIndex cap s.tree s.own k
    let h' := if rootSplit then s.height + 1 else s.height
    let s' : IndexInsertState := { tree := t', height := h', own := own', overflow := s.overflow }
    (.ok (s', rootSplit), s')

end VSqlite.Specs.BTree
