/-
  Human-owned formal specification of SQLite3 B-tree overflow-chain validation,
  payload materialization, and overflow-chain construction (`Specs.BTree.Overflow`).
  Mirrors `crates/vsqlite-core/src/btree/overflow.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.BTree.Cell

namespace VSqlite.Specs.BTree

open VSqlite.Specs (Error)

/-- Size in bytes of the 4-byte big-endian `next_page` header on every overflow page. -/
def overflowHeaderSize : Nat := 4

/-- Payload byte capacity of a single overflow page (`usableSize - 4`). -/
def overflowPageCap (usableSize : Nat) : Nat :=
  usableSize - overflowHeaderSize

/-- Exact number of overflow pages needed to store `overflowLen` bytes. -/
def overflowPagesNeeded (usableSize overflowLen : Nat) : Nat :=
  if overflowLen == 0 then 0
  else (overflowLen - 1) / overflowPageCap usableSize + 1

/-- Abstract page-store model for overflow-chain validation and construction. -/
structure OverflowDb where
  pageCount  : Nat
  usableSize : Nat
  pageData   : Nat → Option (List UInt8)

/-- Functional page update on `OverflowDb`. -/
def OverflowDb.setPage (db : OverflowDb) (p : Nat) (bytes : List UInt8) : OverflowDb :=
  { db with pageData := fun q => if q == p then some bytes else db.pageData q }

/-- Checks whether `usableSize` is within the SQLite3 valid range `[480, 65536]`. -/
def validUsableSize (usableSize : Nat) : Prop :=
  minUsablePageSizeNat ≤ usableSize ∧ usableSize ≤ maxPageSizeNat

/-- Decidable check for `validUsableSize`. -/
def isValidUsableSize (usableSize : Nat) : Bool :=
  decide (minUsablePageSizeNat ≤ usableSize ∧ usableSize ≤ maxPageSizeNat)

/-- Reads the 4-byte big-endian `next_page` pointer from 1-based overflow page `p`. -/
def nextOverflowPage (db : OverflowDb) (p : Nat) : Option Nat :=
  if !isValidUsableSize db.usableSize then none
  else
    match db.pageData p with
    | none => none
    | some bytes =>
        if bytes.length < db.usableSize then none
        else
          match readBeU32List bytes with
          | none => none
          | some nxt => some nxt.toNat

/-- Extracts `takeLen` payload bytes starting at offset 4 of 1-based overflow page `p`. -/
def overflowPagePayload (db : OverflowDb) (p : Nat) (takeLen : Nat) : Option (List UInt8) :=
  if !isValidUsableSize db.usableSize then none
  else if takeLen > overflowPageCap db.usableSize then none
  else
    match db.pageData p with
    | none => none
    | some bytes =>
        if bytes.length < db.usableSize then none
        else some ((bytes.drop overflowHeaderSize).take takeLen)

/-- Bounded fuel-driven overflow-chain traversal with visited-page tracking. -/
def validateOverflowAux
    (db : OverflowDb) (cur : Nat) (fuel : Nat) (visited : List Nat)
    : Except Error (List Nat) :=
  if cur == 0 then
    .ok []
  else
    match fuel with
    | 0 => .error .corrupt
    | fuel' + 1 =>
        if cur > db.pageCount || visited.contains cur then
          .error .corrupt
        else
          match nextOverflowPage db cur with
          | none => .error .corrupt
          | some nxt =>
              match validateOverflowAux db nxt fuel' (cur :: visited) with
              | .error e => .error e
              | .ok rest => .ok (cur :: rest)

/-- Validates an overflow chain starting at `first` for `overflowLen` bytes using `fuel`. -/
def validateOverflow
    (db : OverflowDb) (first overflowLen fuel : Nat) : Except Error (List Nat) :=
  if !isValidUsableSize db.usableSize then
    .error .corrupt
  else
    match validateOverflowAux db first fuel [] with
    | .error e => .error e
    | .ok chain =>
        if chain.length == overflowPagesNeeded db.usableSize overflowLen then
          .ok chain
        else
          .error .corrupt

/-- Exact `next_page` link chain predicate from `first` through `chain` terminating at `0`. -/
def ChainLinks (db : OverflowDb) : Nat → List Nat → Prop
  | first, [] => first = 0
  | first, q :: rest =>
      first = q ∧ 1 ≤ q ∧ q ≤ db.pageCount ∧
      ∃ nxt, nextOverflowPage db q = some nxt ∧ ChainLinks db nxt rest

/-- Core overflow-chain invariant: valid usable size, acyclic (duplicate-free),
    in-range pages, exact `next_page` links ending at 0, and exact page count. -/
def OverflowChainInv
    (db : OverflowDb) (first overflowLen : Nat) (chain : List Nat) : Prop :=
  validUsableSize db.usableSize ∧
  chain.Nodup ∧
  ChainLinks db first chain ∧
  chain.length = overflowPagesNeeded db.usableSize overflowLen

/-- `k`-step reachability along `nextOverflowPage` within in-range pages. -/
def ReachesIn (db : OverflowDb) : Nat → Nat → Nat → Prop
  | 0, a, b => a = b
  | k + 1, a, b =>
      1 ≤ a ∧ a ≤ db.pageCount ∧
      ∃ nxt, nextOverflowPage db a = some nxt ∧ ReachesIn db k nxt b

/-- Extracts `remaining` payload bytes across `chain`. -/
def overflowBytes
    (db : OverflowDb) (chain : List Nat) (remaining : Nat) : Except Error (List UInt8) :=
  match chain with
  | [] =>
      if remaining == 0 then .ok [] else .error .corrupt
  | p :: rest =>
      let takeLen := min remaining (overflowPageCap db.usableSize)
      match overflowPagePayload db p takeLen with
      | none => .error .corrupt
      | some chunk =>
          match overflowBytes db rest (remaining - takeLen) with
          | .error e => .error e
          | .ok tail => .ok (chunk ++ tail)

/-- Composes `inlineBytes` with the overflow bytes stored in `chain`. -/
def materializeOverflow
    (db : OverflowDb) (inlineBytes : List UInt8) (chain : List Nat) (overflowLen : Nat)
    : Except Error (List UInt8) :=
  if !isValidUsableSize db.usableSize then
    .error .corrupt
  else if chain.length != overflowPagesNeeded db.usableSize overflowLen then
    .error .corrupt
  else
    match overflowBytes db chain overflowLen with
    | .error e => .error e
    | .ok ovBytes => .ok (inlineBytes ++ ovBytes)

/-- Validates and materializes a full cell payload (`inlineBytes` + overflow chain). -/
def readPayload
    (db : OverflowDb) (inlineBytes : List UInt8) (first overflowLen : Nat)
    : Except Error (List UInt8) :=
  match validateOverflow db first overflowLen (db.pageCount + 1) with
  | .error e => .error e
  | .ok chain => materializeOverflow db inlineBytes chain overflowLen

/-- Encodes a `UInt32` into 4 big-endian bytes. -/
def writeBeU32List (v : UInt32) : List UInt8 :=
  [ ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 8)  &&& 0xFF).toUInt8,
    (v &&& 0xFF).toUInt8 ]

/-- Constructs a `usableSize`-byte overflow page image with `nextPage` header,
    `chunk` payload bytes, and trailing zero padding. -/
def mkOverflowPage (usableSize : Nat) (nextPage : UInt32) (chunk : List UInt8) : List UInt8 :=
  writeBeU32List nextPage ++ chunk ++ List.replicate (overflowPageCap usableSize - chunk.length) 0

/-- Helper writing `payload` into the exact list of `pages`, returning `(db', firstPage)`. -/
def buildOverflowAux
    (db : OverflowDb) (payload : List UInt8) (pages : List Nat)
    : Except Error (OverflowDb × Nat) :=
  match pages with
  | [] =>
      if payload.isEmpty then .ok (db, 0) else .error .corrupt
  | p :: rest =>
      let cap := overflowPageCap db.usableSize
      let chunk := payload.take cap
      let tailPayload := payload.drop cap
      match buildOverflowAux db tailPayload rest with
      | .error e => .error e
      | .ok (db', nextPage) =>
          let pageImg := mkOverflowPage db.usableSize (UInt32.ofNat nextPage) chunk
          .ok (db'.setPage p pageImg, p)

/-- Constructs an overflow chain for `payload` into caller-supplied fresh, disjoint `freePages`. -/
def buildOverflow
    (db : OverflowDb) (payload : List UInt8) (freePages : List Nat)
    : Except Error (OverflowDb × Nat) :=
  if !isValidUsableSize db.usableSize then
    .error .corrupt
  else
    let needed := overflowPagesNeeded db.usableSize payload.length
    if freePages.length < needed then
      .error .corrupt
    else
      let selected := freePages.take needed
      if !(decide selected.Nodup) || !(selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount))) then
        .error .corrupt
      else
        buildOverflowAux db payload selected

end VSqlite.Specs.BTree
