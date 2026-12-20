/-
  Human-owned formal specification for the SQLite3 Write-Ahead Log (WAL)
  frame chain, committed prefix recovery, and logical database replay (`Specs.WalLog`).
  Mirrors `crates/vsqlite-core/src/wal/` and `crates/vsqlite-core/src/pager/tx.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.CrashDisk
import Specs.WalCodec
import Specs.PagerState

namespace VSqlite.Specs.WalLog

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState

/-- An abstract WAL frame: its 24-byte header paired with its page payload bytes. -/
structure WalFrame where
  header : WalFrameHeader
  pageData : List UInt8
  deriving DecidableEq, Repr

/-- Total byte size of one on-disk WAL frame for a given `pageSize`. -/
def walFrameSize (pageSize : Nat) : Nat :=
  walFrameHeaderSize + pageSize

/-- Encodes a single WAL frame as its 24-byte header followed by `pageData`. -/
def encodeWalFrame (f : WalFrame) : List UInt8 :=
  encodeWalFrameHeader f.header ++ f.pageData

/-- Encodes a sequence of WAL frames consecutively. -/
def encodeWalFrames (frames : List WalFrame) : List UInt8 :=
  frames.flatMap encodeWalFrame

/-- Whether a WAL frame marks the end of a committed transaction (`db_size > 0`). -/
def isCommitFrame (f : WalFrame) : Bool :=
  f.header.dbSizeAfterCommit != 0

/--
Validity of a single WAL frame relative to WAL header `hdr` and the preceding
cumulative checksum `prev`:
- `pageData` has exact length `hdr.pageSize`
- `pageNumber` is 1-based (`> 0`)
- `salt1` and `salt2` match the WAL header
- cumulative checksum over `(pageNumber, dbSizeAfterCommit, pageData)` matches
  `(header.checksum1, header.checksum2)`
-/
def ValidFrame (hdr : WalHeader) (prev : UInt32 × UInt32) (f : WalFrame) : Prop :=
  f.pageData.length = hdr.pageSize.toNat ∧
  0 < f.header.pageNumber.toNat ∧
  f.header.salt1 = hdr.salt1 ∧
  f.header.salt2 = hdr.salt2 ∧
  verifyWalFrameChecksum f.header f.pageData prev hdr.endian = Except.ok true

/--
A sequence of WAL frames forms a valid checksum chain starting from `init`
when every frame satisfies `ValidFrame` with respect to the previous frame's
stored checksum.
-/
def ValidFrameChain (hdr : WalHeader) : (UInt32 × UInt32) → List WalFrame → Prop
  | _, [] => True
  | prev, f :: rest =>
    ValidFrame hdr prev f ∧
    ValidFrameChain hdr (f.header.checksum1, f.header.checksum2) rest

/-- The running cumulative checksum after a sequence of WAL frames. -/
def chainChecksum (init : UInt32 × UInt32) : List WalFrame → UInt32 × UInt32
  | [] => init
  | f :: rest => chainChecksum (f.header.checksum1, f.header.checksum2) rest

/--
Decodes the longest valid chain of consecutive WAL frames starting from
`bytes` (the WAL body after the 32-byte header) with initial checksum `prev`.
Stops at the first incomplete, salt-mismatched, zero-page-number, or
checksum-mismatched frame.
-/
def decodeValidFramesAux
    (hdr : WalHeader)
    (frameSize : Nat)
    (hpos : 0 < frameSize)
    (prev : UInt32 × UInt32)
    (bytes : List UInt8) : List WalFrame :=
  if hlen : frameSize ≤ bytes.length then
    let frameBytes := bytes.take frameSize
    let headerBytes := frameBytes.take walFrameHeaderSize
    let pageBytes := frameBytes.drop walFrameHeaderSize
    match decodeWalFrameHeader headerBytes with
    | Except.error _ => []
    | Except.ok fh =>
      let checksumOk := match verifyWalFrameChecksum fh pageBytes prev hdr.endian with
        | Except.ok true => true
        | _ => false
      if decide (0 < fh.pageNumber.toNat) &&
         (fh.salt1 == hdr.salt1) &&
         (fh.salt2 == hdr.salt2) &&
         checksumOk then
        let rest := bytes.drop frameSize
        have : rest.length < bytes.length := by
          simp only [rest, List.length_drop]
          omega
        ⟨fh, pageBytes⟩ ::
          decodeValidFramesAux hdr frameSize hpos (fh.checksum1, fh.checksum2) rest
      else
        []
  else
    []
termination_by bytes.length

/--
Keeps the longest prefix of `frames` ending at a commit frame (`db_size > 0`).
Returns `[]` if no frame in `frames` has `db_size > 0`.
-/
def trimToLastCommit : List WalFrame → List WalFrame
  | [] => []
  | f :: rest =>
    let tail := trimToLastCommit rest
    if tail.isEmpty then
      if isCommitFrame f then [f] else []
    else
      f :: tail

/--
Recovers the committed prefix of WAL frames from a raw `.db-wal` byte image:
decodes the 32-byte header, scans the longest valid checksum chain, and trims
trailing uncommitted frames after the last commit frame (`db_size > 0`).
-/
def CommittedPrefix (bytes : List UInt8) : List WalFrame :=
  match decodeWalHeader bytes with
  | Except.error _ => []
  | Except.ok hdr =>
    let frameSize := walFrameSize hdr.pageSize.toNat
    have hpos : 0 < frameSize := by
      simp only [frameSize, walFrameSize, walFrameHeaderSize]
      omega
    trimToLastCommit
      (decodeValidFramesAux hdr frameSize hpos (hdr.checksum1, hdr.checksum2)
        (bytes.drop walHeaderSize))

/-- Applies one WAL frame to a logical database view. -/
def applyWalFrame (db : LogicalDb) (f : WalFrame) : LogicalDb :=
  fun page =>
    if f.header.pageNumber.toNat == page.1 then
      some f.pageData
    else
      db page

/-- Replays a sequence of WAL frames in order onto a logical database view. -/
def applyWal (db : LogicalDb) (frames : List WalFrame) : LogicalDb :=
  frames.foldl applyWalFrame db

/--
Constructs a single WAL frame with its cumulative checksum computed from `prev`.
Returns `Except.error` if `pageData` is not 8-byte-aligned.
-/
def buildWalFrame
    (hdr : WalHeader)
    (prev : UInt32 × UInt32)
    (pageNo : UInt32)
    (dbSizeAfterCommit : UInt32)
    (pageData : PageBytes) : Except Error WalFrame :=
  let framePrefix := writeBeU32 pageNo ++ writeBeU32 dbSizeAfterCommit
  match walChecksum framePrefix prev hdr.endian with
  | Except.error e => Except.error e
  | Except.ok afterHeader =>
    match walChecksum pageData afterHeader hdr.endian with
    | Except.error e => Except.error e
    | Except.ok (c1, c2) =>
      Except.ok {
        header := {
          pageNumber := pageNo
          dbSizeAfterCommit := dbSizeAfterCommit
          salt1 := hdr.salt1
          salt2 := hdr.salt2
          checksum1 := c1
          checksum2 := c2
        }
        pageData := pageData
      }

/--
Builds the chained WAL frames for a transaction's dirty pages, setting
`dbSizeAfterCommit` to `dbSize` ONLY on the final frame and `0` on all prior frames.
-/
def buildTxFrames
    (hdr : WalHeader)
    (prev : UInt32 × UInt32)
    (dbSize : UInt32) :
    List (UInt32 × PageBytes) → Except Error (List WalFrame)
  | [] => Except.ok []
  | [(pageNo, pageData)] =>
    match buildWalFrame hdr prev pageNo dbSize pageData with
    | Except.error e => Except.error e
    | Except.ok f => Except.ok [f]
  | (pageNo, pageData) :: rest =>
    match buildWalFrame hdr prev pageNo 0 pageData with
    | Except.error e => Except.error e
    | Except.ok f =>
      match buildTxFrames hdr (f.header.checksum1, f.header.checksum2) dbSize rest with
      | Except.error e => Except.error e
      | Except.ok tail => Except.ok (f :: tail)

/--
Explicit collision-freedom / checksum-integrity hypothesis for crash recovery
of uncommitted bytes written past a synced WAL boundary:
no valid frame decoded from the torn/reordered tail `tailBytes` has `db_size > 0`.

Stating this as a theorem hypothesis keeps the proof 100% kernel-checked with
zero custom axioms.
-/
def NoForgedCommitFrame
    (hdr : WalHeader)
    (prev : UInt32 × UInt32)
    (tailBytes : List UInt8) : Prop :=
  let frameSize := walFrameSize hdr.pageSize.toNat
  have hpos : 0 < frameSize := by
    simp only [frameSize, walFrameSize, walFrameHeaderSize]
    omega
  ∀ f, f ∈ decodeValidFramesAux hdr frameSize hpos prev tailBytes →
    isCommitFrame f = false

/-- Buffers a single WAL frame as a header write followed by a page payload write. -/
def bufferWalFrame (disk : Disk) (offset : Nat) (f : WalFrame) : Disk :=
  let d1 := stepWrite disk offset (encodeWalFrameHeader f.header)
  stepWrite d1 (offset + walFrameHeaderSize) f.pageData

/-- Buffers a list of WAL frames consecutively starting at `offset`. -/
def bufferWalFrames (disk : Disk) (offset : Nat) : List WalFrame → Disk
  | [] => disk
  | f :: rest =>
    bufferWalFrames (bufferWalFrame disk offset f) (offset + (encodeWalFrame f).length) rest

end VSqlite.Specs.WalLog
