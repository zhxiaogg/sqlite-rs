/-
  Human-owned formal specification of SQLite3 B-tree slotted-page codec,
  cell allocation, and defragmentation (`Specs.BTree.Page`).
  Mirrors `crates/vsqlite-core/src/btree/page.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.Core
import Specs.Header
import Specs.BTree.Cell

namespace VSqlite.Specs.BTree

open VSqlite.Specs (Error sqliteHeaderSize)

/-- Maximum fragmented free bytes before defragmenting. -/
def maxFragmentedFreeBytes : Nat := 60

/-- Minimum size of a SQLite3 freeblock in bytes. -/
def minFreeblockSize : Nat := 4

/-- Valid SQLite3 page size as a `Nat` (power of two in `512..=65536`). -/
def isValidPageSizeNat (ps : Nat) : Bool :=
  ps == 512 || ps == 1024 || ps == 2048 || ps == 4096 ||
  ps == 8192 || ps == 16384 || ps == 32768 || ps == 65536

/-- Configuration describing the geometry of a SQLite3 B-tree page. -/
structure PageConfig where
  pageSize : Nat
  reservedBytes : Nat
  isPageOne : Bool
  deriving DecidableEq, Repr

/-- Number of usable bytes on the page (`pageSize - reservedBytes`). -/
def PageConfig.usableSize (cfg : PageConfig) : Nat :=
  cfg.pageSize - cfg.reservedBytes

/-- Byte offset where the B-tree page header begins (`100` on page 1, `0` otherwise). -/
def PageConfig.headerOffset (cfg : PageConfig) : Nat :=
  if cfg.isPageOne then sqliteHeaderSize else 0

/-- Validity predicate for a `PageConfig`. -/
def PageConfig.isValid (cfg : PageConfig) : Bool :=
  isValidPageSizeNat cfg.pageSize &&
  decide (cfg.reservedBytes ≤ 255) &&
  decide (minUsablePageSizeNat ≤ cfg.usableSize)

/-- A freeblock entry in the B-tree page's freeblock chain. -/
structure Freeblock where
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- A cell stored in the slotted page (physical byte offset + raw cell bytes). -/
structure CellSlot where
  offset : Nat
  data : List UInt8
  deriving DecidableEq, Repr

/-- Structured representation of a SQLite3 B-tree slotted page. -/
structure Page where
  cfg : PageConfig
  kind : PageKind
  rightMostChild : Option UInt32
  cellContentStart : Nat
  fragmentedFreeBytes : UInt8
  cells : List CellSlot
  freeblocks : List Freeblock
  pageOneHeader : List UInt8
  reservedTrailer : List UInt8
  deriving DecidableEq, Repr

/-- End offset of the B-tree page header and cell pointer array. -/
def Page.headerAndPointerEnd (p : Page) : Nat :=
  p.cfg.headerOffset + p.kind.headerSize + 2 * p.cells.length

/-- Logical ordered sequence of cell byte lists, independent of physical offsets. -/
def cellSeq (p : Page) : List (List UInt8) :=
  p.cells.map (·.data)

/-- Inserts `x` into `xs` at 0-based position `idx`. -/
def insertAt {α : Type} (xs : List α) (idx : Nat) (x : α) : List α :=
  xs.take idx ++ [x] ++ xs.drop idx

/-- Two half-open byte intervals `[aStart, aStart + aLen)` and `[bStart, bStart + bLen)`
    are disjoint. -/
def IntervalsDisjoint (aStart aLen bStart bLen : Nat) : Prop :=
  aStart + aLen ≤ bStart ∨ bStart + bLen ≤ aStart

/-- Decidable check for `IntervalsDisjoint`. -/
def intervalsDisjointBool (aStart aLen bStart bLen : Nat) : Bool :=
  decide (aStart + aLen ≤ bStart ∨ bStart + bLen ≤ aStart)

/-- Pairwise disjointness over a list of `(start, len)` intervals. -/
def PairwiseDisjoint : List (Nat × Nat) → Prop
  | [] => True
  | (s, l) :: rest =>
      (∀ p ∈ rest, IntervalsDisjoint s l p.1 p.2) ∧ PairwiseDisjoint rest

/-- Decidable boolean check for `PairwiseDisjoint`. -/
def pairwiseDisjointBool : List (Nat × Nat) → Bool
  | [] => true
  | (s, l) :: rest =>
      rest.all (fun p => intervalsDisjointBool s l p.1 p.2) && pairwiseDisjointBool rest

/-- Freeblock chain is strictly increasing and non-overlapping. -/
def FreeblockChainOrdered : List Freeblock → Prop
  | [] => True
  | [_] => True
  | fb1 :: fb2 :: rest =>
      fb1.offset + fb1.size ≤ fb2.offset ∧ FreeblockChainOrdered (fb2 :: rest)

/-- All cell and freeblock extents as `(offset, length)` pairs. -/
def Page.allExtents (p : Page) : List (Nat × Nat) :=
  p.cells.map (fun c => (c.offset, c.data.length)) ++
  p.freeblocks.map (fun fb => (fb.offset, fb.size))

/-- Full structural invariant (`PageInv`) for a verified SQLite3 B-tree slotted page. -/
structure PageInv (p : Page) : Prop where
  cfgValid : p.cfg.isValid = true
  rmcMatchesKind : p.rightMostChild.isSome = p.kind.isInterior
  pageOneHeaderLen : p.pageOneHeader.length = p.cfg.headerOffset
  reservedTrailerLen : p.reservedTrailer.length = p.cfg.reservedBytes
  headerBeforeContent : p.headerAndPointerEnd ≤ p.cellContentStart
  contentWithinUsable : p.cellContentStart ≤ p.cfg.usableSize
  cellsValid : ∀ c ∈ p.cells,
    0 < c.data.length ∧
    p.cellContentStart ≤ c.offset ∧
    c.offset + c.data.length ≤ p.cfg.usableSize ∧
    isValidCellBytes p.kind p.cfg.usableSize c.data = true
  freeblocksValid : ∀ fb ∈ p.freeblocks,
    minFreeblockSize ≤ fb.size ∧
    p.cellContentStart ≤ fb.offset ∧
    fb.offset + fb.size ≤ p.cfg.usableSize
  freeblocksOrdered : FreeblockChainOrdered p.freeblocks
  extentsDisjoint : PairwiseDisjoint p.allExtents

/-! ### Byte-Buffer Helpers -/

/-- Extracts `len` bytes starting at `off`. -/
def sliceBytes (bs : List UInt8) (off len : Nat) : List UInt8 :=
  (bs.drop off).take len

/-- Overwrites `data` starting at offset `off` in `bs`. -/
def patchBytes (bs : List UInt8) (off : Nat) (data : List UInt8) : List UInt8 :=
  bs.take off ++ data ++ bs.drop (off + data.length)

/-- Reads a big-endian 16-bit unsigned integer at `off` in `bs`. -/
def readBeU16At (bs : List UInt8) (off : Nat) : Option Nat :=
  match sliceBytes bs off 2 with
  | [b0, b1] => some (b0.toNat * 256 + b1.toNat)
  | _ => none

/-- Encodes a `Nat` (`< 65536`) as 2 big-endian bytes. -/
def writeBeU16 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

/-- Reads a big-endian 32-bit unsigned integer at `off` in `bs`. -/
def readBeU32At (bs : List UInt8) (off : Nat) : Option UInt32 :=
  readBeU32List (sliceBytes bs off 4)

/-- Encodes a `UInt32` as 4 big-endian bytes. -/
def writeBeU32 (x : UInt32) : List UInt8 :=
  [ ((x >>> 24) &&& 0xff).toUInt8,
    ((x >>> 16) &&& 0xff).toUInt8,
    ((x >>> 8)  &&& 0xff).toUInt8,
    (x &&& 0xff).toUInt8 ]

/-! ### Decoding -/

/-- Decodes `count` cell pointers starting at `ptrArrayStart + idx * 2`. -/
def decodeCellsAux (kind : PageKind) (usable contentStart ptrArrayStart : Nat)
    (bytes : List UInt8) : Nat → Nat → Except Error (List CellSlot)
  | 0, _ => .ok []
  | count + 1, idx =>
      match readBeU16At bytes (ptrArrayStart + idx * 2) with
      | none => .error .corrupt
      | some ptr =>
          if ptr < contentStart || usable ≤ ptr then
            .error .corrupt
          else
            let cellSlice := sliceBytes bytes ptr (usable - ptr)
            match parseCell kind usable cellSlice with
            | .error _ => .error .corrupt
            | .ok (_, cellLen) =>
                if cellLen == 0 || ptr + cellLen > usable then
                  .error .corrupt
                else
                  let data := sliceBytes bytes ptr cellLen
                  if isValidCellBytes kind usable data then
                    match decodeCellsAux kind usable contentStart ptrArrayStart bytes count (idx + 1) with
                    | .error _ => .error .corrupt
                    | .ok rest => .ok ({ offset := ptr, data := data } :: rest)
                  else
                    .error .corrupt

/-- Decodes the freeblock chain starting at `curFb` with fuel `fuel`. -/
def decodeFreeblocksAux (usable contentStart : Nat) (bytes : List UInt8)
    : Nat → Nat → Except Error (List Freeblock)
  | _, 0 => .ok []
  | 0, _ => .error .corrupt
  | fuel + 1, curFb =>
      if curFb < contentStart || curFb + minFreeblockSize > usable then
        .error .corrupt
      else
        match readBeU16At bytes curFb, readBeU16At bytes (curFb + 2) with
        | some nextFb, some fbSize =>
            if fbSize < minFreeblockSize || curFb + fbSize > usable then
              .error .corrupt
            else if nextFb != 0 && nextFb < curFb + fbSize then
              .error .corrupt
            else
              match decodeFreeblocksAux usable contentStart bytes fuel nextFb with
              | .error _ => .error .corrupt
              | .ok rest => .ok ({ offset := curFb, size := fbSize } :: rest)
        | _, _ => .error .corrupt

/-- Total SQLite3 B-tree slotted-page decoder.
    Returns `.ok page` (satisfying `PageInv`) or `.error .corrupt`. -/
def decodePage (cfg : PageConfig) (bytes : List UInt8) : Except Error Page :=
  if !cfg.isValid || bytes.length != cfg.pageSize then
    .error .corrupt
  else
    let usable := cfg.usableSize
    let hdrOff := cfg.headerOffset
    match bytes[hdrOff]? with
    | none => .error .corrupt
    | some kindByte =>
        match PageKind.fromByte kindByte with
        | .error _ => .error .corrupt
        | .ok kind =>
            match readBeU16At bytes (hdrOff + 1),
                  readBeU16At bytes (hdrOff + 3),
                  readBeU16At bytes (hdrOff + 5),
                  bytes[hdrOff + 7]? with
            | some firstFb, some cellCount, some rawContentStart, some fragBytes =>
                let contentStart := if rawContentStart == 0 then 65536 else rawContentStart
                let rmcRes : Except Error (Option UInt32) :=
                  if kind.isInterior then
                    match readBeU32At bytes (hdrOff + 8) with
                    | some rmc => .ok (some rmc)
                    | none => .error .corrupt
                  else
                    .ok none
                match rmcRes with
                | .error _ => .error .corrupt
                | .ok rmc =>
                    let ptrStart := hdrOff + kind.headerSize
                    let ptrEnd := ptrStart + 2 * cellCount
                    if ptrEnd > contentStart || contentStart > usable then
                      .error .corrupt
                    else
                      match decodeCellsAux kind usable contentStart ptrStart bytes cellCount 0 with
                      | .error _ => .error .corrupt
                      | .ok cells =>
                          match decodeFreeblocksAux usable contentStart bytes (usable / minFreeblockSize) firstFb with
                          | .error _ => .error .corrupt
                          | .ok freeblocks =>
                              let p : Page := {
                                cfg := cfg
                                kind := kind
                                rightMostChild := rmc
                                cellContentStart := contentStart
                                fragmentedFreeBytes := fragBytes
                                cells := cells
                                freeblocks := freeblocks
                                pageOneHeader := sliceBytes bytes 0 hdrOff
                                reservedTrailer := sliceBytes bytes usable cfg.reservedBytes
                              }
                              if pairwiseDisjointBool p.allExtents then
                                .ok p
                              else
                                .error .corrupt
            | _, _, _, _ => .error .corrupt

/-! ### Canonical Encoding -/

/-- Writes cell pointers and cell bodies into `buf`. -/
def writeCells (ptrArrayStart : Nat) : Nat → List CellSlot → List UInt8 → List UInt8
  | _, [], buf => buf
  | idx, c :: rest, buf =>
      let buf1 := patchBytes buf (ptrArrayStart + idx * 2) (writeBeU16 c.offset)
      let buf2 := patchBytes buf1 c.offset c.data
      writeCells ptrArrayStart (idx + 1) rest buf2

/-- Writes freeblock chain headers `(nextOffset, size)` into `buf`. -/
def writeFreeblocks : List Freeblock → List UInt8 → List UInt8
  | [], buf => buf
  | [fb], buf =>
      patchBytes buf fb.offset (writeBeU16 0 ++ writeBeU16 fb.size)
  | fb1 :: fb2 :: rest, buf =>
      let buf1 := patchBytes buf fb1.offset (writeBeU16 fb2.offset ++ writeBeU16 fb1.size)
      writeFreeblocks (fb2 :: rest) buf1

/-- Canonical encoder for a `Page`. -/
def encodePage (p : Page) : List UInt8 :=
  let buf0 := List.replicate p.cfg.pageSize (0 : UInt8)
  let buf1 := patchBytes buf0 0 p.pageOneHeader
  let hdrOff := p.cfg.headerOffset
  let firstFb := match p.freeblocks with
    | [] => 0
    | fb :: _ => fb.offset
  let rawContentStart := if p.cellContentStart == 65536 then 0 else p.cellContentStart
  let hdrBytes : List UInt8 :=
    [p.kind.toByte] ++
    writeBeU16 firstFb ++
    writeBeU16 p.cells.length ++
    writeBeU16 rawContentStart ++
    [p.fragmentedFreeBytes] ++
    (match p.rightMostChild with
     | some rmc => writeBeU32 rmc
     | none => [])
  let buf2 := patchBytes buf1 hdrOff hdrBytes
  let ptrStart := hdrOff + p.kind.headerSize
  let buf3 := writeCells ptrStart 0 p.cells buf2
  let buf4 := writeFreeblocks p.freeblocks buf3
  patchBytes buf4 p.cfg.usableSize p.reservedTrailer

/-! ### Defragmentation & Cell Allocation -/

/-- Packs cells contiguously downward from `cursor`, preserving logical order. -/
def packCells : Nat → List CellSlot → List CellSlot × Nat
  | cursor, [] => ([], cursor)
  | cursor, c :: rest =>
      let nextCursor := cursor - c.data.length
      let (packedRest, finalCursor) := packCells nextCursor rest
      ({ offset := nextCursor, data := c.data } :: packedRest, finalCursor)

/-- Defragments a slotted page, packing all cells contiguously at the end of the usable
    region and clearing all freeblocks and fragmented free bytes. -/
def defrag (p : Page) : Page :=
  let (packed, finalStart) := packCells p.cfg.usableSize p.cells
  { p with
    cellContentStart := finalStart
    fragmentedFreeBytes := 0
    cells := packed
    freeblocks := [] }

/-- Searches `fbs` for the first freeblock that can satisfy `cellLen`, returning
    `(cellOffset, updatedFreeblocks, updatedFragmentedBytes)` on success. -/
def allocFromFreeblocks (cellLen : Nat) (fragBytes : UInt8)
    : List Freeblock → Option (Nat × List Freeblock × UInt8)
  | [] => none
  | fb :: rest =>
      if cellLen ≤ fb.size then
        let rem := fb.size - cellLen
        if rem == 0 then
          some (fb.offset, rest, fragBytes)
        else if minFreeblockSize ≤ rem then
          some (fb.offset + rem, { offset := fb.offset, size := rem } :: rest, fragBytes)
        else if fragBytes.toNat + rem ≤ maxFragmentedFreeBytes then
          some (fb.offset + rem, rest, UInt8.ofNat (fragBytes.toNat + rem))
        else
          match allocFromFreeblocks cellLen fragBytes rest with
          | none => none
          | some (off, rest', frag') => some (off, fb :: rest', frag')
      else
        match allocFromFreeblocks cellLen fragBytes rest with
        | none => none
        | some (off, rest', frag') => some (off, fb :: rest', frag')

/-- Allocates space for `cell` and inserts it at logical position `idx`.
    Returns `some p'` if the cell is valid and fits, or `none` otherwise. -/
def allocCell (p : Page) (idx : Nat) (cell : List UInt8) : Option Page :=
  if idx > p.cells.length || !isValidCellBytes p.kind p.cfg.usableSize cell then
    none
  else
    let cellLen := cell.length
    let newHeaderEnd := p.headerAndPointerEnd + 2
    -- 1. Try freeblock reuse
    match (if newHeaderEnd ≤ p.cellContentStart then
             allocFromFreeblocks cellLen p.fragmentedFreeBytes p.freeblocks
           else none) with
    | some (off, newFbs, newFrag) =>
        some { p with
          fragmentedFreeBytes := newFrag
          cells := insertAt p.cells idx { offset := off, data := cell }
          freeblocks := newFbs }
    | none =>
        -- 2. Try bump-down allocation
        if newHeaderEnd + cellLen ≤ p.cellContentStart then
          let newStart := p.cellContentStart - cellLen
          some { p with
            cellContentStart := newStart
            cells := insertAt p.cells idx { offset := newStart, data := cell } }
        else
          -- 3. Defragment and try bump-down allocation
          let pd := defrag p
          if newHeaderEnd + cellLen ≤ pd.cellContentStart then
            let newStart := pd.cellContentStart - cellLen
            some { pd with
              cellContentStart := newStart
              cells := insertAt pd.cells idx { offset := newStart, data := cell } }
          else
            none

end VSqlite.Specs.BTree
