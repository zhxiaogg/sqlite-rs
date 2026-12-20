/-
  Human-owned formal specification of SQLite3 freelist trunk/leaf validation
  and page allocation/deallocation (`Specs.BTree.FreeList`).
  Mirrors `crates/vsqlite-core/src/btree/freelist.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.BTree.Cell
import Specs.BTree.Overflow
import Specs.BTree.Ownership

namespace VSqlite.Specs.BTree

open VSqlite.Specs (Error)

/-- Size in bytes of the freelist trunk header (`4B next_trunk + 4B leaf_count`). -/
def freelistTrunkHeaderSize : Nat := 8

/-- Size in bytes of each big-endian leaf page ID entry on a trunk page. -/
def freelistEntrySize : Nat := 4

/-- Maximum leaf page IDs that fit on a single freelist trunk page: `(usableSize - 8) / 4`. -/
def freelistMaxLeaves (usableSize : Nat) : Nat :=
  (usableSize - freelistTrunkHeaderSize) / freelistEntrySize

/-- Abstract page-store model for freelist validation and allocation. -/
structure FreeListDb where
  pageCount  : Nat
  usableSize : Nat
  pageData   : Nat → Option (List UInt8)

/-- Functional page update on `FreeListDb`. -/
def FreeListDb.setPage (db : FreeListDb) (p : Nat) (bytes : List UInt8) : FreeListDb :=
  { db with pageData := fun q => if q == p then some bytes else db.pageData q }

/-- Functional database extension adding a zero-initialized page at `pageCount + 1`. -/
def FreeListDb.extendPage (db : FreeListDb) : FreeListDb × Nat :=
  let newPage := db.pageCount + 1
  ({ db with
      pageCount := newPage
      pageData := fun q =>
        if q == newPage then some (List.replicate db.usableSize 0) else db.pageData q },
    newPage)

/-- Decodes `count` consecutive big-endian 4-byte leaf page IDs from `bytes`. -/
def decodeLeafIds : List UInt8 → Nat → Option (List Nat)
  | _, 0 => some []
  | bytes, n + 1 =>
      match readBeU32List bytes with
      | none => none
      | some v =>
          match decodeLeafIds (bytes.drop 4) n with
          | none => none
          | some rest => some (v.toNat :: rest)

/-- Reads and decodes a freelist trunk page `p` into `(nextTrunk, leaves)`. -/
def readTrunkPage (db : FreeListDb) (p : Nat) : Option (Nat × List Nat) :=
  if !isValidUsableSize db.usableSize then none
  else
    match db.pageData p with
    | none => none
    | some bytes =>
        if bytes.length < db.usableSize then none
        else
          match readBeU32List bytes, readBeU32List (bytes.drop 4) with
          | some nextU32, some countU32 =>
              let cnt := countU32.toNat
              if cnt > freelistMaxLeaves db.usableSize then none
              else
                match decodeLeafIds (bytes.drop 8) cnt with
                | none => none
                | some leaves => some (nextU32.toNat, leaves)
          | _, _ => none

/-- Encodes a list of 1-based leaf page IDs as consecutive big-endian 4-byte words. -/
def encodeLeafIds : List Nat → List UInt8
  | [] => []
  | p :: rest => writeBeU32List (UInt32.ofNat p) ++ encodeLeafIds rest

/-- Encodes a freelist trunk page (`nextTrunk`, `leaves.length`, `leaves`), zero-padded
    to `usableSize` bytes. -/
def encodeTrunkPage (usableSize nextTrunk : Nat) (leaves : List Nat) : List UInt8 :=
  let body :=
    writeBeU32List (UInt32.ofNat nextTrunk) ++
    writeBeU32List (UInt32.ofNat leaves.length) ++
    encodeLeafIds leaves
  body ++ List.replicate (usableSize - body.length) 0

/-- Validated representation of a single freelist trunk page and its leaves. -/
structure TrunkEntry where
  page      : Nat
  nextTrunk : Nat
  leaves    : List Nat
  deriving DecidableEq, Repr

/-- Flattens all free page IDs (each trunk page followed by its leaf pages). -/
def flattenFreeList : List TrunkEntry → List Nat
  | [] => []
  | t :: rest => (t.page :: t.leaves) ++ flattenFreeList rest

/-- Validates a trunk's leaf list against `pageCount`, `reserved`, and previously `seen` pages,
    returning the updated `seen` list on success. -/
def validateTrunkLeaves
    (pageCount : Nat) (leaves reserved seen : List Nat) : Except Error (List Nat) :=
  match leaves with
  | [] => .ok seen
  | l :: rest =>
      if l == 0 || l > pageCount || reserved.contains l || seen.contains l then
        .error .corrupt
      else
        validateTrunkLeaves pageCount rest reserved (l :: seen)

/-- Fuel-bounded freelist trunk/leaf traversal with visited-page and reserved-page checks. -/
def validateFreelistAux
    (db : FreeListDb) (cur fuel : Nat) (reserved seen : List Nat)
    : Except Error (List TrunkEntry) :=
  if cur == 0 then
    .ok []
  else
    match fuel with
    | 0 => .error .corrupt
    | fuel' + 1 =>
        if cur > db.pageCount || reserved.contains cur || seen.contains cur then
          .error .corrupt
        else
          match readTrunkPage db cur with
          | none => .error .corrupt
          | some (nxt, leaves) =>
              if nxt > db.pageCount then
                .error .corrupt
              else
                match validateTrunkLeaves db.pageCount leaves reserved (cur :: seen) with
                | .error e => .error e
                | .ok seen' =>
                    match validateFreelistAux db nxt fuel' reserved seen' with
                    | .error e => .error e
                    | .ok rest =>
                        .ok ({ page := cur, nextTrunk := nxt, leaves := leaves } :: rest)

/-- Total, fuel-bounded SQLite3 freelist validator. -/
def validateFreelist
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat)
    : Except Error (List TrunkEntry) :=
  if !isValidUsableSize db.usableSize then
    .error .corrupt
  else
    match validateFreelistAux db firstTrunk fuel reserved [] with
    | .error e => .error e
    | .ok trunks =>
        if (flattenFreeList trunks).length == expectedTotal then
          .ok trunks
        else
          .error .corrupt

/-- Exact trunk-chain link predicate from `firstTrunk` through `trunks` ending at `0`. -/
def TrunkChainLinks (db : FreeListDb) : Nat → List TrunkEntry → Prop
  | first, [] => first = 0
  | first, t :: rest =>
      first = t.page ∧
      1 ≤ t.page ∧ t.page ≤ db.pageCount ∧
      t.nextTrunk ≤ db.pageCount ∧
      readTrunkPage db t.page = some (t.nextTrunk, t.leaves) ∧
      TrunkChainLinks db t.nextTrunk rest

/-- Core freelist invariant: valid usable size, valid trunk chain ending at `0`,
    duplicate-free flattened free pages (no duplicate trunks/leaves or trunk/leaf aliasing),
    all free pages in `1..=pageCount`, disjoint from `reserved`, and exact `totalFree` count. -/
def FreeListInv
    (db : FreeListDb) (firstTrunk totalFree : Nat) (reserved : List Nat)
    (trunks : List TrunkEntry) : Prop :=
  validUsableSize db.usableSize ∧
  TrunkChainLinks db firstTrunk trunks ∧
  (flattenFreeList trunks).Nodup ∧
  allInRange db.pageCount (flattenFreeList trunks) ∧
  Disjoint reserved (flattenFreeList trunks) ∧
  (flattenFreeList trunks).length = totalFree

/-- `k`-step trunk reachability along `readTrunkPage` within in-range pages. -/
def TrunkReachesIn (db : FreeListDb) : Nat → Nat → Nat → Prop
  | 0, a, b => a = b
  | k + 1, a, b =>
      1 ≤ a ∧ a ≤ db.pageCount ∧
      ∃ nxt leaves, readTrunkPage db a = some (nxt, leaves) ∧
        nxt ≤ db.pageCount ∧ TrunkReachesIn db k nxt b

/-- Mutable freelist allocator state. -/
structure FreeListState where
  db         : FreeListDb
  firstTrunk : Nat
  totalFree  : Nat

/-- Allocates one page from the freelist (popping the last leaf of `firstTrunk`,
    or popping an empty `firstTrunk` itself), or extends the database with a fresh page
    when the freelist is empty. -/
def allocPage (st : FreeListState) : Except Error (FreeListState × Nat) :=
  if !isValidUsableSize st.db.usableSize then
    .error .corrupt
  else if st.firstTrunk == 0 then
    if st.totalFree != 0 then
      .error .corrupt
    else if st.db.pageCount + 1 ≥ UInt32.size then
      .error .corrupt
    else
      let (db', newPage) := st.db.extendPage
      .ok ({ db := db', firstTrunk := 0, totalFree := 0 }, newPage)
  else
    if st.totalFree == 0 || st.firstTrunk > st.db.pageCount then
      .error .corrupt
    else
      match readTrunkPage st.db st.firstTrunk with
      | none => .error .corrupt
      | some (nxt, leaves) =>
          if nxt > st.db.pageCount || nxt == st.firstTrunk then
            .error .corrupt
          else
            match leaves.getLast? with
            | some leaf =>
                if leaf == 0 || leaf > st.db.pageCount || leaf == st.firstTrunk then
                  .error .corrupt
                else
                  let newLeaves := leaves.dropLast
                  let encoded := encodeTrunkPage st.db.usableSize nxt newLeaves
                  let db' := st.db.setPage st.firstTrunk encoded
                  .ok ({ db := db', firstTrunk := st.firstTrunk, totalFree := st.totalFree - 1 }, leaf)
            | none =>
                let newTotal := st.totalFree - 1
                if (nxt == 0 && newTotal != 0) || (nxt != 0 && newTotal == 0) then
                  .error .corrupt
                else
                  .ok ({ db := st.db, firstTrunk := nxt, totalFree := newTotal }, st.firstTrunk)

/-- Returns a live/reserved page `p` (`1 ≤ p ≤ pageCount`) to the freelist:
    appends `p` to `firstTrunk` if space remains (`leaves.length < maxLeaves`),
    otherwise turns `p` into a new `firstTrunk` pointing to the previous `firstTrunk`. -/
def freePage (st : FreeListState) (p : Nat) : Except Error FreeListState :=
  if !isValidUsableSize st.db.usableSize then
    .error .corrupt
  else if p == 0 || p > st.db.pageCount || st.totalFree ≥ st.db.pageCount then
    .error .corrupt
  else if st.firstTrunk == 0 then
    if st.totalFree != 0 then
      .error .corrupt
    else
      let encoded := encodeTrunkPage st.db.usableSize 0 []
      let db' := st.db.setPage p encoded
      .ok { db := db', firstTrunk := p, totalFree := 1 }
  else
    if st.totalFree == 0 || p == st.firstTrunk || st.firstTrunk > st.db.pageCount then
      .error .corrupt
    else
      match readTrunkPage st.db st.firstTrunk with
      | none => .error .corrupt
      | some (nxt, leaves) =>
          if leaves.length < freelistMaxLeaves st.db.usableSize then
            let encoded := encodeTrunkPage st.db.usableSize nxt (leaves ++ [p])
            let db' := st.db.setPage st.firstTrunk encoded
            .ok { db := db', firstTrunk := st.firstTrunk, totalFree := st.totalFree + 1 }
          else
            let encoded := encodeTrunkPage st.db.usableSize st.firstTrunk []
            let db' := st.db.setPage p encoded
            .ok { db := db', firstTrunk := p, totalFree := st.totalFree + 1 }

end VSqlite.Specs.BTree
