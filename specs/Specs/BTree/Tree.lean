/-
  Human-owned formal specification of SQLite3 Table B+Trees (`0x05`/`0x0D`),
  Index B-Trees (`0x02`/`0x0A`), separate map abstractions (`AbsTable`, `AbsIndex`),
  page-graph representation, cycle predicate, and fuel-bounded tree validator (`validateTree`).

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Map

namespace VSqlite.Specs.BTree

/-- Distinguishes Table B+Trees (`0x05`/`0x0D`) from Index B-Trees (`0x02`/`0x0A`). -/
inductive TreeKind where
  | table
  | index
  deriving DecidableEq, Repr

/-- Abstract validated Table B+Tree: interior nodes hold `(leftChild, separatorRowId)`
    cells and a `right` child; leaf nodes hold `(rowid, payload)` entries. -/
inductive TableTree where
  | leaf (pageNo : Nat) (entries : List (RowId × Payload))
  | interior (pageNo : Nat) (cells : List (TableTree × RowId)) (right : TableTree)

/-- Abstract validated Index B-Tree: both interior and leaf nodes hold full `IndexKey`
    entries (including trailing rowid suffix). -/
inductive IndexTree where
  | leaf (pageNo : Nat) (entries : List IndexKey)
  | interior (pageNo : Nat) (cells : List (IndexTree × IndexKey)) (right : IndexTree)

/-- Root page number of a `TableTree`. -/
def TableTree.rootPage : TableTree → Nat
  | .leaf p _ => p
  | .interior p _ _ => p

/-- Root page number of an `IndexTree`. -/
def IndexTree.rootPage : IndexTree → Nat
  | .leaf p _ => p
  | .interior p _ _ => p

/-- Height of a `TableTree` (`0` for a single leaf; total levels = `height + 1`). -/
def TableTree.height : TableTree → Nat
  | .leaf _ _ => 0
  | .interior _ _ r => r.height + 1

/-- Height of an `IndexTree` (`0` for a single leaf; total levels = `height + 1`). -/
def IndexTree.height : IndexTree → Nat
  | .leaf _ _ => 0
  | .interior _ _ r => r.height + 1

mutual
  /-- All physical page numbers in a `TableTree` in pre-order. -/
  def TableTree.pages : TableTree → List Nat
    | .leaf p _ => [p]
    | .interior p cells r => p :: TableTree.cellsPages cells ++ r.pages

  def TableTree.cellsPages : List (TableTree × RowId) → List Nat
    | [] => []
    | (c, _) :: rest => c.pages ++ TableTree.cellsPages rest
end

mutual
  /-- All physical page numbers in an `IndexTree` in pre-order. -/
  def IndexTree.pages : IndexTree → List Nat
    | .leaf p _ => [p]
    | .interior p cells r => p :: IndexTree.cellsPages cells ++ r.pages

  def IndexTree.cellsPages : List (IndexTree × IndexKey) → List Nat
    | [] => []
    | (c, _) :: rest => c.pages ++ IndexTree.cellsPages rest
end

mutual
  /-- Map abstraction for a Table B+Tree (`OrderedMap RowId Payload`). -/
  def AbsTable : TableTree → OrderedMap RowId Payload
    | .leaf _ entries => entries
    | .interior _ cells r => AbsTableCells cells ++ AbsTable r

  def AbsTableCells : List (TableTree × RowId) → OrderedMap RowId Payload
    | [] => []
    | (c, _) :: rest => AbsTable c ++ AbsTableCells rest
end

mutual
  /-- Map abstraction for an Index B-Tree (`OrderedMap IndexKey Unit`),
      visiting interior and leaf entries in-order. -/
  def AbsIndex : IndexTree → OrderedMap IndexKey Unit
    | .leaf _ entries => entries.map (fun k => (k, ()))
    | .interior _ cells r => AbsIndexCells cells ++ AbsIndex r

  def AbsIndexCells : List (IndexTree × IndexKey) → OrderedMap IndexKey Unit
    | [] => []
    | (c, k) :: rest => AbsIndex c ++ [(k, ())] ++ AbsIndexCells rest
end

/-- Checks `lo < k ≤ hi` for Table B+Tree separator/leaf keys. -/
def tableKeyInBounds (lo hi : Option RowId) (k : RowId) : Bool :=
  (match lo with | none => true | some l => compareRowid k l == .gt) &&
  (match hi with | none => true | some u => compareRowid k u != .gt)

/-- Checks `lo < k < hi` (strict!) for Index B-Tree interior/leaf keys. -/
def indexKeyInBounds (lo hi : Option IndexKey) (k : IndexKey) : Bool :=
  (match lo with | none => true | some l => compareRecordBinary k l == .gt) &&
  (match hi with | none => true | some u => compareRecordBinary k u == .lt)

/-- Checks that a list of Table leaf entries is strictly increasing and within `(lo, hi]`. -/
def tableLeafEntriesValid (lo hi : Option RowId) : List (RowId × Payload) → Bool
  | [] => true
  | (k, _) :: rest =>
      tableKeyInBounds lo hi k && tableLeafEntriesValid (some k) hi rest

/-- Checks that a list of Index leaf entries is strictly increasing and within `(lo, hi)`. -/
def indexLeafEntriesValid (lo hi : Option IndexKey) : List IndexKey → Bool
  | [] => true
  | k :: rest =>
      indexKeyInBounds lo hi k && indexLeafEntriesValid (some k) hi rest

mutual
  /-- Structural, uniform-depth, and separator-order invariant for a `TableTree`. -/
  def TableTreeInv (lo hi : Option RowId) : Nat → TableTree → Prop
    | 0, .leaf _ entries => tableLeafEntriesValid lo hi entries = true
    | _ + 1, .leaf _ _ => False
    | 0, .interior _ _ _ => False
    | h + 1, .interior _ cells r => TableCellsInv lo hi h cells r

  /-- Helper invariant for the ordered `(child, separator)` cells and rightmost child. -/
  def TableCellsInv (lo hi : Option RowId) (h : Nat) :
      List (TableTree × RowId) → TableTree → Prop
    | [], r => TableTreeInv lo hi h r
    | (c, k) :: rest, r =>
        tableKeyInBounds lo hi k = true ∧
        TableTreeInv lo (some k) h c ∧
        TableCellsInv (some k) hi h rest r
end

mutual
  /-- Structural, uniform-depth, and strict separator-order invariant for an `IndexTree`. -/
  def IndexTreeInv (lo hi : Option IndexKey) : Nat → IndexTree → Prop
    | 0, .leaf _ entries => indexLeafEntriesValid lo hi entries = true
    | _ + 1, .leaf _ _ => False
    | 0, .interior _ _ _ => False
    | h + 1, .interior _ cells r => IndexCellsInv lo hi h cells r

  /-- Helper invariant for ordered Index interior `(child, fullKey)` cells and rightmost child. -/
  def IndexCellsInv (lo hi : Option IndexKey) (h : Nat) :
      List (IndexTree × IndexKey) → IndexTree → Prop
    | [], r => IndexTreeInv lo hi h r
    | (c, k) :: rest, r =>
        indexKeyInBounds lo hi k = true ∧
        IndexTreeInv lo (some k) h c ∧
        IndexCellsInv (some k) hi h rest r
end

/-- Raw decoded node stored at a physical page in a `PageGraph`. -/
inductive RawNode where
  | leafTable (entries : List (RowId × Payload))
  | interiorTable (cells : List (Nat × RowId)) (right : Nat)
  | leafIndex (entries : List IndexKey)
  | interiorIndex (cells : List (Nat × IndexKey)) (right : Nat)

/-- Abstract database page graph (`1..pageCount`) mapping page numbers to raw B-tree nodes. -/
structure PageGraph where
  pageCount : Nat
  get : Nat → Option RawNode

/-- Direct child-pointer edge `u → v` in a `PageGraph`. -/
def PageEdge (g : PageGraph) (u v : Nat) : Prop :=
  1 ≤ u ∧ u ≤ g.pageCount ∧
  match g.get u with
  | some (.interiorTable cells r) => (∃ k, (v, k) ∈ cells) ∨ v = r
  | some (.interiorIndex cells r) => (∃ k, (v, k) ∈ cells) ∨ v = r
  | _ => False

/-- Reflexive-transitive reachability in `g`. -/
inductive Reachable (g : PageGraph) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable g u u
  | step {u v w : Nat} : PageEdge g u v → Reachable g v w → Reachable g u w

/-- Non-empty (≥ 1 edge) reachability in `g`. -/
def ReachablePos (g : PageGraph) (u v : Nat) : Prop :=
  ∃ w, PageEdge g u w ∧ Reachable g w v

/-- `g` has a cycle reachable from `root`. -/
def HasReachableCycle (g : PageGraph) (root : Nat) : Prop :=
  ∃ p, Reachable g root p ∧ ReachablePos g p p

/-- Result of `validateTree`. -/
inductive ValidatedTree where
  | table (tree : TableTree) (height : Nat)
  | index (tree : IndexTree) (height : Nat)

mutual
  /-- Fuel-bounded, visited-set validator for Table B+Trees on a `PageGraph`. -/
  def validateTableGo (g : PageGraph) : Nat → List Nat → Option RowId → Option RowId → Nat →
      Option (TableTree × Nat × List Nat)
    | 0, _, _, _, _ => none
    | fuel + 1, visited, lo, hi, p =>
        if p = 0 ∨ p > g.pageCount ∨ p ∈ visited then none
        else
          match g.get p with
          | some (.leafTable entries) =>
              if tableLeafEntriesValid lo hi entries then
                some (.leaf p entries, 0, p :: visited)
              else none
          | some (.interiorTable cells right) =>
              match validateTableCells g fuel (p :: visited) lo hi cells right with
              | some (builtCells, rightTree, childH, vis') =>
                  some (.interior p builtCells rightTree, childH + 1, vis')
              | none => none
          | _ => none

  def validateTableCells (g : PageGraph) (fuel : Nat) (visited : List Nat)
      (lo hi : Option RowId) : List (Nat × RowId) → Nat →
      Option (List (TableTree × RowId) × TableTree × Nat × List Nat)
    | [], right =>
        match validateTableGo g fuel visited lo hi right with
        | some (rTree, rh, vis') => some ([], rTree, rh, vis')
        | none => none
    | (cp, k) :: rest, right =>
        if !tableKeyInBounds lo hi k then none
        else
          match validateTableGo g fuel visited lo (some k) cp with
          | none => none
          | some (cTree, ch, vis1) =>
              match validateTableCells g fuel vis1 (some k) hi rest right with
              | none => none
              | some (restCells, rTree, rh, vis2) =>
                  if ch = rh then
                    some ((cTree, k) :: restCells, rTree, rh, vis2)
                  else none
end

mutual
  /-- Fuel-bounded, visited-set validator for Index B-Trees on a `PageGraph`. -/
  def validateIndexGo (g : PageGraph) : Nat → List Nat → Option IndexKey → Option IndexKey → Nat →
      Option (IndexTree × Nat × List Nat)
    | 0, _, _, _, _ => none
    | fuel + 1, visited, lo, hi, p =>
        if p = 0 ∨ p > g.pageCount ∨ p ∈ visited then none
        else
          match g.get p with
          | some (.leafIndex entries) =>
              if indexLeafEntriesValid lo hi entries then
                some (.leaf p entries, 0, p :: visited)
              else none
          | some (.interiorIndex cells right) =>
              match validateIndexCells g fuel (p :: visited) lo hi cells right with
              | some (builtCells, rightTree, childH, vis') =>
                  some (.interior p builtCells rightTree, childH + 1, vis')
              | none => none
          | _ => none

  def validateIndexCells (g : PageGraph) (fuel : Nat) (visited : List Nat)
      (lo hi : Option IndexKey) : List (Nat × IndexKey) → Nat →
      Option (List (IndexTree × IndexKey) × IndexTree × Nat × List Nat)
    | [], right =>
        match validateIndexGo g fuel visited lo hi right with
        | some (rTree, rh, vis') => some ([], rTree, rh, vis')
        | none => none
    | (cp, k) :: rest, right =>
        if !indexKeyInBounds lo hi k then none
        else
          match validateIndexGo g fuel visited lo (some k) cp with
          | none => none
          | some (cTree, ch, vis1) =>
              match validateIndexCells g fuel vis1 (some k) hi rest right with
              | none => none
              | some (restCells, rTree, rh, vis2) =>
                  if ch = rh then
                    some ((cTree, k) :: restCells, rTree, rh, vis2)
                  else none
end

/-- Top-level total, fuel-bounded B-tree validator. -/
def validateTree (g : PageGraph) (kind : TreeKind) (root : Nat) (fuel : Nat) :
    Option ValidatedTree :=
  match kind with
  | .table =>
      match validateTableGo g fuel [] none none root with
      | some (t, h, _) => some (.table t h)
      | none => none
  | .index =>
      match validateIndexGo g fuel [] none none root with
      | some (t, h, _) => some (.index t h)
      | none => none

mutual
  /-- Embedding predicate: every node of `TableTree` matches the raw node at its page in `g`. -/
  def TableTreeMatchesGraph (g : PageGraph) : TableTree → Prop
    | .leaf p entries =>
        1 ≤ p ∧ p ≤ g.pageCount ∧ g.get p = some (.leafTable entries)
    | .interior p cells r =>
        1 ≤ p ∧ p ≤ g.pageCount ∧
        g.get p = some (.interiorTable (cells.map (fun c => (c.1.rootPage, c.2))) r.rootPage) ∧
        TableCellsMatchGraph g cells ∧
        TableTreeMatchesGraph g r

  def TableCellsMatchGraph (g : PageGraph) : List (TableTree × RowId) → Prop
    | [] => True
    | (c, _) :: rest => TableTreeMatchesGraph g c ∧ TableCellsMatchGraph g rest
end

mutual
  /-- Embedding predicate: every node of `IndexTree` matches the raw node at its page in `g`. -/
  def IndexTreeMatchesGraph (g : PageGraph) : IndexTree → Prop
    | .leaf p entries =>
        1 ≤ p ∧ p ≤ g.pageCount ∧ g.get p = some (.leafIndex entries)
    | .interior p cells r =>
        1 ≤ p ∧ p ≤ g.pageCount ∧
        g.get p = some (.interiorIndex (cells.map (fun c => (c.1.rootPage, c.2))) r.rootPage) ∧
        IndexCellsMatchGraph g cells ∧
        IndexTreeMatchesGraph g r

  def IndexCellsMatchGraph (g : PageGraph) : List (IndexTree × IndexKey) → Prop
    | [] => True
    | (c, _) :: rest => IndexTreeMatchesGraph g c ∧ IndexCellsMatchGraph g rest
end

end VSqlite.Specs.BTree
