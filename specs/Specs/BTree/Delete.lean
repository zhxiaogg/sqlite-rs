/-
  Human-owned formal specification of SQLite3 Table B+Tree (`0x05`/`0x0D`) and
  Index B-Tree (`0x02`/`0x0A`) deletion, sibling rebalancing (redistribution &
  merges), root shrinkage, overflow/page reclamation, and rollback error
  atomicity (Phase 2.6).

  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/
import Specs.BTree.Tree
import Specs.BTree.Ownership
import Specs.BTree.Insert

namespace VSqlite.Specs.BTree

/-! ### 1. Abstract `OrderedMap.erase` & `DisjointFreeAndOverflow` -/

namespace OrderedMap

/-- Abstract key-ordered erasure from an `OrderedMap` under `cmp`. -/
def erase {K V : Type} (cmp : K → K → Ordering) (k : K) :
    OrderedMap K V → OrderedMap K V
  | [] => []
  | (ek, ev) :: rest =>
      match cmp k ek with
      | .eq => rest
      | .lt => (ek, ev) :: rest
      | .gt => (ek, ev) :: erase cmp k rest

end OrderedMap

/-- Key-ordered erasure from an Index leaf key list. -/
def eraseIndexKey (k : IndexKey) : List IndexKey → List IndexKey
  | [] => []
  | ek :: rest =>
      match compareRecordBinary k ek with
      | .eq => rest
      | .lt => ek :: rest
      | .gt => ek :: eraseIndexKey k rest

/-- Extended disjointness invariant: all overflow pages are duplicate-free, disjoint from
    B-tree node pages, contained in `reserved`, and both `treePages` and overflow pages
    are disjoint from `free`. -/
def DisjointFreeAndOverflow {K : Type} (treePages reserved free : List Nat)
    (ov : List (K × List Nat)) : Prop :=
  DisjointOverflow treePages reserved ov ∧
  Disjoint free treePages ∧
  Disjoint free (allOverflowPages ov)

/-! ### 2. Page & Overflow Reclamation Helpers -/

/-- Releases a list of physical pages one by one back to the freelist via `ownFree`. -/
def freePagesOwn (st : OwnershipState) : List Nat → OwnershipState
  | [] => st
  | p :: ps => freePagesOwn (ownFree st p) ps

/-- Removes the first overflow-page binding matching `k` under `cmp`, returning
    `(releasedPages, remainingBindings)`. -/
def popOverflowEntry {K : Type} (cmp : K → K → Ordering) (k : K) :
    List (K × List Nat) → List Nat × List (K × List Nat)
  | [] => ([], [])
  | (ek, ps) :: rest =>
      if cmp k ek == .eq then (ps, rest)
      else
        let (found, rest') := popOverflowEntry cmp k rest
        (found, (ek, ps) :: rest')

/-! ### 3. Table B+Tree Rebalancing (Merge & Redistribution) & Root Shrinkage -/

/-- Result of rebalancing an adjacent pair of Table siblings `(left, sep, right)`. -/
inductive TableRebalRes where
  | merged (node : TableTree) (st : OwnershipState)
  | pair (left : TableTree) (sep : RowId) (right : TableTree) (st : OwnershipState)

/-- Checks that `sep` is strictly greater than the last separator of `cL` (always true
    whenever `rL` is non-empty, and ensures `cL ++ [(rL, sep)] ++ cR` has strictly
    increasing Table interior separators). -/
def tableSepStrict (cL : List (TableTree × RowId)) (sep : RowId) : Bool :=
  match cL.getLast? with
  | none => true
  | some (_, lastK) => compareRowid lastK sep == .lt

/-- Rebalances an adjacent pair of Table B+Tree siblings `(l, sep, r)`:
    - Merges `l` and `r` into `l`'s page (freeing `r`'s page via `ownFree`) when combined
      entries fit in `cap`.
    - Redistributes entries across `l` and `r` (updating `sep`) when either sibling is
      below `minFill`.
    - Otherwise leaves `(l, sep, r)` unchanged. -/
def rebalanceTablePair (cap minFill : Nat) (l : TableTree) (sep : RowId) (r : TableTree)
    (st : OwnershipState) : TableRebalRes :=
  match l, r with
  | .leaf pL eL, .leaf pR eR =>
      let combined := eL ++ eR
      if combined.length ≤ cap then
        .merged (.leaf pL combined) (ownFree st pR)
      else if eL.length < minFill ∨ eR.length < minFill then
        let mid := combined.length / 2
        let (left', sep', right') := splitTableLeafEntries combined mid
        .pair (.leaf pL left') sep' (.leaf pR right') st
      else
        .pair (.leaf pL eL) sep (.leaf pR eR) st
  | .interior pL cL rL, .interior pR cR rR =>
      if tableSepStrict cL sep then
        let combined := cL ++ [(rL, sep)] ++ cR
        if combined.length ≤ cap then
          .merged (.interior pL combined rR) (ownFree st pR)
        else if cL.length < minFill ∨ cR.length < minFill then
          let mid := combined.length / 2
          let (l', sep', r') := splitTableInteriorCells pL pR combined rR mid
          .pair l' sep' r' st
        else
          .pair (.interior pL cL rL) sep (.interior pR cR rR) st
      else
        .pair (.interior pL cL rL) sep (.interior pR cR rR) st
  | l, r => .pair l sep r st

/-- Collapses a 1-child interior Table root `(.interior p [] child)` into `reRootTable child p`,
    preserving root page ID `p` and freeing `child.rootPage` via `ownFree`. -/
def shrinkTableRoot (t : TableTree) (st : OwnershipState) : TableTree × OwnershipState × Bool :=
  match t with
  | .interior p [] child => (reRootTable child p, ownFree st child.rootPage, true)
  | other => (other, st, false)

/-! ### 4. Table B+Tree Recursive Deletion -/

mutual
  /-- Recursive descent + bottom-up rebalancing for `TableTree` deletion. -/
  def deleteTableGo (cap minFill : Nat) (t : TableTree) (st : OwnershipState) (k : RowId) :
      TableTree × OwnershipState :=
    match t with
    | .leaf p entries =>
        (.leaf p (OrderedMap.erase compareRowid k entries), st)
    | .interior p cells r =>
        let (cells', r', st') := deleteTableCells cap minFill cells r st k
        (.interior p cells' r', st')
  termination_by sizeOf t

  /-- Deletes `k` from the unique child of a Table interior node whose range covers `k`,
      then rebalances the modified child against its adjacent sibling. -/
  def deleteTableCells (cap minFill : Nat) (cells : List (TableTree × RowId)) (r : TableTree)
      (st : OwnershipState) (k : RowId) :
      List (TableTree × RowId) × TableTree × OwnershipState :=
    match cells with
    | [] =>
        let (r', st') := deleteTableGo cap minFill r st k
        ([], r', st')
    | [(c, ck)] =>
        if compareRowid k ck != .gt then
          let (c', st') := deleteTableGo cap minFill c st k
          match rebalanceTablePair cap minFill c' ck r st' with
          | .merged m st'' => ([], m, st'')
          | .pair l' sep' r' st'' => ([(l', sep')], r', st'')
        else
          let (r', st') := deleteTableGo cap minFill r st k
          match rebalanceTablePair cap minFill c ck r' st' with
          | .merged m st'' => ([], m, st'')
          | .pair l' sep' r' st'' => ([(l', sep')], r', st'')
    | (c, ck) :: (c2, ck2) :: rest =>
        if compareRowid k ck != .gt then
          let (c', st') := deleteTableGo cap minFill c st k
          match rebalanceTablePair cap minFill c' ck c2 st' with
          | .merged m st'' => ((m, ck2) :: rest, r, st'')
          | .pair l' sep' r' st'' => ((l', sep') :: (r', ck2) :: rest, r, st'')
        else
          let (rest', r', st') := deleteTableCells cap minFill ((c2, ck2) :: rest) r st k
          ((c, ck) :: rest', r', st')
  termination_by sizeOf cells + sizeOf r
end

/-- Top-level Table B+Tree deletion with rebalancing and root shrinkage. -/
def deleteTable (cap minFill : Nat) (t : TableTree) (st : OwnershipState) (k : RowId) :
    TableTree × OwnershipState × Bool :=
  let (t', st') := deleteTableGo cap minFill t st k
  shrinkTableRoot t' st'

/-! ### 5. Index B-Tree Rebalancing, Predecessor Extraction & Root Shrinkage -/

/-- Result of rebalancing an adjacent pair of Index siblings `(left, sep, right)`. -/
inductive IndexRebalRes where
  | merged (node : IndexTree) (st : OwnershipState)
  | pair (left : IndexTree) (sep : IndexKey) (right : IndexTree) (st : OwnershipState)

/-- Rebalances an adjacent pair of Index B-Tree siblings `(l, sep, r)`:
    - Demotes/pulls down `sep` on merge (freeing `r`'s page via `ownFree`), or
    - Redistributes entries and promotes a new separator key when underfull. -/
def rebalanceIndexPair (cap minFill : Nat) (l : IndexTree) (sep : IndexKey) (r : IndexTree)
    (st : OwnershipState) : IndexRebalRes :=
  match l, r with
  | .leaf pL eL, .leaf pR eR =>
      let combined := eL ++ [sep] ++ eR
      if combined.length ≤ cap then
        .merged (.leaf pL combined) (ownFree st pR)
      else if eL.length < minFill ∨ eR.length < minFill then
        let mid := combined.length / 2
        let (left', sep', right') := splitIndexLeafEntries combined mid
        .pair (.leaf pL left') sep' (.leaf pR right') st
      else
        .pair (.leaf pL eL) sep (.leaf pR eR) st
  | .interior pL cL rL, .interior pR cR rR =>
      let combined := cL ++ [(rL, sep)] ++ cR
      if combined.length ≤ cap then
        .merged (.interior pL combined rR) (ownFree st pR)
      else if cL.length < minFill ∨ cR.length < minFill then
        let mid := combined.length / 2
        let (l', sep', r') := splitIndexInteriorCells pL pR combined rR mid
        .pair l' sep' r' st
      else
        .pair (.interior pL cL rL) sep (.interior pR cR rR) st
  | l, r => .pair l sep r st

/-- Collapses a 1-child interior Index root `(.interior p [] child)` into `reRootIndex child p`,
    preserving root page ID `p` and freeing `child.rootPage` via `ownFree`. -/
def shrinkIndexRoot (t : IndexTree) (st : OwnershipState) : IndexTree × OwnershipState × Bool :=
  match t with
  | .interior p [] child => (reRootIndex child p, ownFree st child.rootPage, true)
  | other => (other, st, false)

/-- Extracts the maximum key (in-order predecessor) from a non-empty `IndexTree`,
    returning `some (maxKey, treeWithoutMax)` or `none` if the tree has no entries. -/
def extractMaxIndex : IndexTree → Option (IndexKey × IndexTree)
  | .leaf p entries =>
      match entries.reverse with
      | [] => none
      | last :: revInit => some (last, .leaf p revInit.reverse)
  | .interior p cells r =>
      match extractMaxIndex r with
      | some (maxK, r') => some (maxK, .interior p cells r')
      | none => none

mutual
  /-- Recursive descent + interior predecessor swap + bottom-up rebalancing for `IndexTree`. -/
  def deleteIndexGo (cap minFill : Nat) (t : IndexTree) (st : OwnershipState) (k : IndexKey) :
      IndexTree × OwnershipState :=
    match t with
    | .leaf p entries =>
        (.leaf p (eraseIndexKey k entries), st)
    | .interior p cells r =>
        let (cells', r', st') := deleteIndexCells cap minFill cells r st k
        (.interior p cells' r', st')
  termination_by sizeOf t

  /-- Deletes `k` from an Index interior node:
      - If `k == ck`, replaces `ck` with the in-order predecessor from `c` (when present)
        and rebalances; if `c` has no entries, removes `ck` via `rebalanceIndexPair` or
        leaves valid structure.
      - Otherwise descends into the unique child covering `k` and rebalances. -/
  def deleteIndexCells (cap minFill : Nat) (cells : List (IndexTree × IndexKey)) (r : IndexTree)
      (st : OwnershipState) (k : IndexKey) :
      List (IndexTree × IndexKey) × IndexTree × OwnershipState :=
    match cells with
    | [] =>
        let (r', st') := deleteIndexGo cap minFill r st k
        ([], r', st')
    | [(c, ck)] =>
        match compareRecordBinary k ck with
        | .eq =>
            match extractMaxIndex c with
            | some (pred, c') =>
                match rebalanceIndexPair cap minFill c' pred r st with
                | .merged m st'' => ([], m, st'')
                | .pair l' sep' r' st'' => ([(l', sep')], r', st'')
            | none => ([(c, ck)], r, st)
        | .lt =>
            let (c', st') := deleteIndexGo cap minFill c st k
            match rebalanceIndexPair cap minFill c' ck r st' with
            | .merged m st'' => ([], m, st'')
            | .pair l' sep' r' st'' => ([(l', sep')], r', st'')
        | .gt =>
            let (r', st') := deleteIndexGo cap minFill r st k
            match rebalanceIndexPair cap minFill c ck r' st' with
            | .merged m st'' => ([], m, st'')
            | .pair l' sep' r' st'' => ([(l', sep')], r', st'')
    | (c, ck) :: (c2, ck2) :: rest =>
        match compareRecordBinary k ck with
        | .eq =>
            match extractMaxIndex c with
            | some (pred, c') =>
                match rebalanceIndexPair cap minFill c' pred c2 st with
                | .merged m st'' => ((m, ck2) :: rest, r, st'')
                | .pair l' sep' r' st'' => ((l', sep') :: (r', ck2) :: rest, r, st'')
            | none => ((c, ck) :: (c2, ck2) :: rest, r, st)
        | .lt =>
            let (c', st') := deleteIndexGo cap minFill c st k
            match rebalanceIndexPair cap minFill c' ck c2 st' with
            | .merged m st'' => ((m, ck2) :: rest, r, st'')
            | .pair l' sep' r' st'' => ((l', sep') :: (r', ck2) :: rest, r, st'')
        | .gt =>
            let (rest', r', st') := deleteIndexCells cap minFill ((c2, ck2) :: rest) r st k
            ((c, ck) :: rest', r', st')
  termination_by sizeOf cells + sizeOf r
end

/-- Top-level Index B-Tree deletion with rebalancing and root shrinkage. -/
def deleteIndex (cap minFill : Nat) (t : IndexTree) (st : OwnershipState) (k : IndexKey) :
    IndexTree × OwnershipState × Bool :=
  let (t', st') := deleteIndexGo cap minFill t st k
  shrinkIndexRoot t' st'

/-! ### 6. Full Structural State, Overflow Reclamation & Rollback Error Atomicity -/

/-- Extended structural invariant for deletion states: adds explicit `DisjointFreeAndOverflow`. -/
def TableDeleteStateInv (s : TableInsertState) : Prop :=
  TableStateInv s ∧
  DisjointFreeAndOverflow s.tree.pages s.own.reserved s.own.free s.overflow

/-- Extended structural invariant for Index deletion states. -/
def IndexDeleteStateInv (s : IndexInsertState) : Prop :=
  IndexStateInv s ∧
  DisjointFreeAndOverflow s.tree.pages s.own.reserved s.own.free s.overflow

mutual
  /-- Predicate guaranteeing every non-root subtree in an `IndexTree` has at least one entry
      (ensuring `extractMaxIndex` always succeeds on interior deletions). -/
  def IndexNonEmptyLeaves : IndexTree → Prop
    | .leaf _ entries => entries ≠ []
    | .interior _ cells r => IndexCellsNonEmpty cells ∧ IndexNonEmptyLeaves r

  def IndexCellsNonEmpty : List (IndexTree × IndexKey) → Prop
    | [] => True
    | (c, _) :: rest => IndexNonEmptyLeaves c ∧ IndexCellsNonEmpty rest
end

/-- Transactional Table deletion with overflow reclamation and rollback on corrupt/error flag:
    returns `(.error (), s)` with the exact pre-state `s` on failure. -/
def deleteTableAtomic (cap minFill : Nat) (ok : Bool) (s : TableInsertState) (k : RowId) :
    Except Unit (TableInsertState × Bool) × TableInsertState :=
  if !ok ∨ cap < 2 then
    (.error (), s)
  else
    let (t', own1, shrunk) := deleteTable cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRowid k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    let s' : TableInsertState := { tree := t', height := h', own := own2, overflow := ov' }
    (.ok (s', shrunk), s')

/-- Transactional Index deletion with overflow reclamation and rollback on corrupt/error flag. -/
def deleteIndexAtomic (cap minFill : Nat) (ok : Bool) (s : IndexInsertState) (k : IndexKey) :
    Except Unit (IndexInsertState × Bool) × IndexInsertState :=
  if !ok ∨ cap < 2 then
    (.error (), s)
  else
    let (t', own1, shrunk) := deleteIndex cap minFill s.tree s.own k
    let (ovFreed, ov') := popOverflowEntry compareRecordBinary k s.overflow
    let own2 := freePagesOwn own1 ovFreed
    let h' := if shrunk then s.height - 1 else s.height
    let s' : IndexInsertState := { tree := t', height := h', own := own2, overflow := ov' }
    (.ok (s', shrunk), s')

end VSqlite.Specs.BTree
