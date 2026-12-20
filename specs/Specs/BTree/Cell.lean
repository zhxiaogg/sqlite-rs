/-
  Human-owned formal specification of SQLite3 B-tree cell parsing (`Specs.BTree.Cell`).
  Mirrors `crates/vsqlite-core/src/btree/cell.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.Core
import Specs.Varint

namespace VSqlite.Specs.BTree

open VSqlite.Specs (Error specDecodeVarint)

/-- Minimum usable page size per SQLite3 specification. -/
def minUsablePageSizeNat : Nat := 480

/-- Maximum valid SQLite3 page size in bytes. -/
def maxPageSizeNat : Nat := 65536

/-- SQLite3 B-tree page kind byte (offset 0 of the B-tree page header). -/
inductive PageKind where
  | interiorIndex
  | interiorTable
  | leafIndex
  | leafTable
  deriving DecidableEq, Repr

/-- Parses a B-tree page kind byte (`0x02`, `0x05`, `0x0A`, `0x0D`). -/
def PageKind.fromByte (b : UInt8) : Except Error PageKind :=
  if b == 0x02 then .ok .interiorIndex
  else if b == 0x05 then .ok .interiorTable
  else if b == 0x0A then .ok .leafIndex
  else if b == 0x0D then .ok .leafTable
  else .error .corrupt

/-- On-disk byte representation of a `PageKind`. -/
def PageKind.toByte : PageKind → UInt8
  | .interiorIndex => 0x02
  | .interiorTable => 0x05
  | .leafIndex     => 0x0A
  | .leafTable     => 0x0D

/-- Returns `true` for interior B-tree pages (`0x02`, `0x05`). -/
def PageKind.isInterior : PageKind → Bool
  | .interiorIndex => true
  | .interiorTable => true
  | .leafIndex     => false
  | .leafTable     => false

/-- Returns `true` for leaf B-tree pages (`0x0A`, `0x0D`). -/
def PageKind.isLeaf (k : PageKind) : Bool := !k.isInterior

/-- Size in bytes of the B-tree page header (`12` for interior, `8` for leaf). -/
def PageKind.headerSize (k : PageKind) : Nat :=
  if k.isInterior then 12 else 8

/-- Decoded representation of a single SQLite3 B-tree cell. -/
inductive ParsedCell where
  | leafTable (totalPayloadLen : UInt64) (rowid : UInt64)
      (inlinePayload : List UInt8) (overflowPage : Option UInt32)
  | interiorTable (leftChild : UInt32) (rowid : UInt64)
  | leafIndex (totalPayloadLen : UInt64)
      (inlinePayload : List UInt8) (overflowPage : Option UInt32)
  | interiorIndex (leftChild : UInt32) (totalPayloadLen : UInt64)
      (inlinePayload : List UInt8) (overflowPage : Option UInt32)
  deriving DecidableEq, Repr

/-- Decodes 4 big-endian bytes into a `UInt32`. -/
def readBeU32List : List UInt8 → Option UInt32
  | b0 :: b1 :: b2 :: b3 :: _ =>
      some ((b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) |||
            (b2.toUInt32 <<< 8)  ||| b3.toUInt32)
  | _ => none

/-- Computes `(inlinePayloadLen, hasOverflow)` per SQLite3 File Format §1.6. -/
def inlinePayloadLen (kind : PageKind) (usableSize : Nat) (totalPayload : UInt64)
    : Option (Nat × Bool) :=
  if usableSize < minUsablePageSizeNat || usableSize > maxPageSizeNat then
    none
  else
    let minLocal := ((usableSize - 12) * 32 / 255) - 23
    let maxLocalOpt : Option Nat := match kind with
      | .leafTable => some (usableSize - 35)
      | .leafIndex | .interiorIndex => some (((usableSize - 12) * 64 / 255) - 23)
      | .interiorTable => none
    match maxLocalOpt with
    | none => none
    | some maxLocal =>
        let p := totalPayload.toNat
        if p ≤ maxLocal then
          some (p, false)
        else
          let k := minLocal + ((p - minLocal) % (usableSize - 4))
          if k ≤ maxLocal then
            some (k, true)
          else
            some (minLocal, true)

/-- Parses a single SQLite3 B-tree cell from the prefix of `bs`, returning
    `(parsedCell, consumedByteLen)` or `.error .corrupt`. -/
def parseCell (kind : PageKind) (usableSize : Nat) (bs : List UInt8)
    : Except Error (ParsedCell × Nat) :=
  if usableSize < minUsablePageSizeNat || usableSize > maxPageSizeNat then
    .error .corrupt
  else
    match kind with
    | .interiorTable =>
        match readBeU32List bs with
        | none => .error .corrupt
        | some leftChild =>
            match specDecodeVarint (bs.drop 4) with
            | none => .error .corrupt
            | some (rowid, vLen) =>
                .ok (.interiorTable leftChild rowid, 4 + vLen)
    | .leafTable =>
        match specDecodeVarint bs with
        | none => .error .corrupt
        | some (totalPayload, pLen) =>
            match specDecodeVarint (bs.drop pLen) with
            | none => .error .corrupt
            | some (rowid, rLen) =>
                match inlinePayloadLen kind usableSize totalPayload with
                | none => .error .corrupt
                | some (inlineLen, hasOverflow) =>
                    let payloadStart := pLen + rLen
                    let payloadEnd := payloadStart + inlineLen
                    if hasOverflow then
                      if payloadEnd + 4 ≤ bs.length then
                        match readBeU32List (bs.drop payloadEnd) with
                        | none => .error .corrupt
                        | some ov =>
                            let payload := (bs.drop payloadStart).take inlineLen
                            .ok (.leafTable totalPayload rowid payload (some ov), payloadEnd + 4)
                      else
                        .error .corrupt
                    else
                      if payloadEnd ≤ bs.length then
                        let payload := (bs.drop payloadStart).take inlineLen
                        .ok (.leafTable totalPayload rowid payload none, payloadEnd)
                      else
                        .error .corrupt
    | .leafIndex =>
        match specDecodeVarint bs with
        | none => .error .corrupt
        | some (totalPayload, pLen) =>
            match inlinePayloadLen kind usableSize totalPayload with
            | none => .error .corrupt
            | some (inlineLen, hasOverflow) =>
                let payloadEnd := pLen + inlineLen
                if hasOverflow then
                  if payloadEnd + 4 ≤ bs.length then
                    match readBeU32List (bs.drop payloadEnd) with
                    | none => .error .corrupt
                    | some ov =>
                        let payload := (bs.drop pLen).take inlineLen
                        .ok (.leafIndex totalPayload payload (some ov), payloadEnd + 4)
                  else
                    .error .corrupt
                else
                  if payloadEnd ≤ bs.length then
                    let payload := (bs.drop pLen).take inlineLen
                    .ok (.leafIndex totalPayload payload none, payloadEnd)
                  else
                    .error .corrupt
    | .interiorIndex =>
        match readBeU32List bs with
        | none => .error .corrupt
        | some leftChild =>
            match specDecodeVarint (bs.drop 4) with
            | none => .error .corrupt
            | some (totalPayload, pLen) =>
                match inlinePayloadLen kind usableSize totalPayload with
                | none => .error .corrupt
                | some (inlineLen, hasOverflow) =>
                    let payloadStart := 4 + pLen
                    let payloadEnd := payloadStart + inlineLen
                    if hasOverflow then
                      if payloadEnd + 4 ≤ bs.length then
                        match readBeU32List (bs.drop payloadEnd) with
                        | none => .error .corrupt
                        | some ov =>
                            let payload := (bs.drop payloadStart).take inlineLen
                            .ok (.interiorIndex leftChild totalPayload payload (some ov), payloadEnd + 4)
                      else
                        .error .corrupt
                    else
                      if payloadEnd ≤ bs.length then
                        let payload := (bs.drop payloadStart).take inlineLen
                        .ok (.interiorIndex leftChild totalPayload payload none, payloadEnd)
                      else
                        .error .corrupt

/-- Returns `true` iff `cell` is a non-empty, exact-length valid B-tree cell. -/
def isValidCellBytes (kind : PageKind) (usableSize : Nat) (cell : List UInt8) : Bool :=
  match parseCell kind usableSize cell with
  | .ok (_, len) => decide (0 < cell.length ∧ len == cell.length)
  | .error _ => false

end VSqlite.Specs.BTree
