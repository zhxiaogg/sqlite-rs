/-
  Human-owned formal specification for WAL Crash Recovery (`RECOVER`) and the
  Multi-Transaction Crash Refinement Theorem (`Specs.CrashRefinement`).

  Imports `Specs.CrashDisk`, `Specs.WalCodec`, `Specs.PagerState`, and `Specs.WalLog`.
  Mirrors `crates/vsqlite-core/src/wal/index.rs`, `wal/recover.rs`, and `pager/tx.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.CrashDisk
import Specs.WalCodec
import Specs.PagerState
import Specs.WalLog

namespace VSqlite.Specs.CrashRefinement

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState
open VSqlite.Specs.WalLog

/-! ### 1. Abstract Transaction History & Replay -/

/-- A transaction's ordered write set of `(pageNo, pageBytes)` updates. -/
abbrev WriteSet := List (PageNo × PageBytes)

/-- An abstract history of committed write transactions. -/
abbrev TxHistory := List WriteSet

/-- `xs` is a prefix of `ys`. -/
def IsPrefixOf {α : Type} (xs ys : List α) : Prop :=
  ∃ rest, xs ++ rest = ys

/-- Applies one page write to a logical database view. -/
def applyPageWrite (db : LogicalDb) (entry : PageNo × PageBytes) : LogicalDb :=
  fun page =>
    if entry.1.1 == page.1 then
      some entry.2
    else
      db page

/-- Replays a single transaction's write set onto a logical database view. -/
def applyWriteSet (db : LogicalDb) (ws : WriteSet) : LogicalDb :=
  ws.foldl applyPageWrite db

/-- Replays an entire transaction history onto a base logical database view. -/
def applyHistory (db : LogicalDb) (history : TxHistory) : LogicalDb :=
  history.foldl applyWriteSet db

/-! ### 2. Arena-Indexed `WalIndex`, `recoverWal`, and WAL-First `logicalView` -/

/-- One-based WAL frame number (`0` denotes no committed frames). -/
abbrev FrameNo := Nat

/--
In-memory WAL index mapping each committed `pageNo` (1-based `Nat`) to its
latest committed 1-based `FrameNo` (`1..=mxFrame`).
-/
abbrev WalIndex := List (Nat × FrameNo)

/-- Looks up the latest committed `FrameNo` for `page` in `index`. -/
def walIndexLookup (index : WalIndex) (page : PageNo) : Option FrameNo :=
  match index with
  | [] => none
  | (p, f) :: rest =>
    if p == page.1 then some f else walIndexLookup rest page

/--
Records a committed `(pageNo, frameNo)` mapping, replacing any earlier entry
for `pageNo` so each page maps to its latest committed frame.
-/
def walIndexRecord (index : WalIndex) (pageNo : Nat) (frameNo : FrameNo) : WalIndex :=
  match index with
  | [] => [(pageNo, frameNo)]
  | (p, f) :: rest =>
    if p == pageNo then (p, frameNo) :: rest else (p, f) :: walIndexRecord rest pageNo frameNo

/-- Builds a `WalIndex` by folding committed frames with 1-based frame numbers. -/
def buildWalIndexAux (index : WalIndex) (nextFrame : FrameNo) : List WalFrame → WalIndex
  | [] => index
  | f :: rest =>
    buildWalIndexAux (walIndexRecord index f.header.pageNumber.toNat nextFrame) (nextFrame + 1) rest

/-- Builds a `WalIndex` from a list of committed frames starting at frame 1. -/
def buildWalIndex (frames : List WalFrame) : WalIndex :=
  buildWalIndexAux [] 1 frames

/-- Result of running total WAL crash recovery (`recoverWal`) on raw `.db-wal` bytes. -/
structure RecoveredWal where
  /-- Validated 32-byte WAL header, or `none` if the WAL has no valid header. -/
  header : Option WalHeader
  /-- Arena-indexed mapping from `PageNo` to latest committed `FrameNo` (`1..=mxFrame`). -/
  index : WalIndex
  /-- Last valid committed frame number (`0` if no commit frame exists). -/
  mxFrame : FrameNo
  /-- Raw `.db-wal` bytes from which `index` was recovered (used by WAL-first reads). -/
  walBytes : List UInt8
  deriving Repr

/--
Total, panic-free WAL recovery mirroring `crates/vsqlite-core/src/wal/recover.rs`:
- Validates the 32-byte WAL header; returns an empty `RecoveredWal` on error.
- Scans the longest valid checksum-chained frame prefix and commits only up to
  the last frame with `db_size_after_commit > 0`.
- Populates `index : WalIndex` mapping each committed `PageNo` to its latest `FrameNo`.
-/
def recoverWal (walBytes : List UInt8) : RecoveredWal :=
  match decodeWalHeader walBytes with
  | Except.error _ =>
    { header := none, index := [], mxFrame := 0, walBytes := walBytes }
  | Except.ok hdr =>
    let committed := CommittedPrefix walBytes
    { header := some hdr
      index := buildWalIndex committed
      mxFrame := committed.length
      walBytes := walBytes }

/--
Reads the page payload for 1-based `frameNo` from `walBytes` given `pageSize`.
Mirrors `WalIndex::frame_page_offset` followed by `wal.read_at`.
-/
def readWalFramePayload (walBytes : List UInt8) (pageSize : Nat) (frameNo : FrameNo) :
    Option PageBytes :=
  if frameNo = 0 then
    none
  else
    let frameSize := walFrameSize pageSize
    let payloadOffset := walHeaderSize + (frameNo - 1) * frameSize + walFrameHeaderSize
    if payloadOffset + pageSize ≤ walBytes.length then
      some ((walBytes.drop payloadOffset).take pageSize)
    else
      none

/--
WAL-first logical database view mirroring `Pager::read_page` after `open_and_recover`:
1. Consult `rec.header` and `walIndexLookup rec.index page`.
2. If mapped to `frameNo` and `readWalFramePayload` succeeds, return that WAL frame's page bytes.
3. Otherwise fall back to the base `.db` image `baseDb page`.
-/
def logicalView (baseDb : LogicalDb) (rec : RecoveredWal) : LogicalDb :=
  fun page =>
    match rec.header with
    | none => baseDb page
    | some hdr =>
      match walIndexLookup rec.index page with
      | none => baseDb page
      | some frameNo =>
        match readWalFramePayload rec.walBytes hdr.pageSize.toNat frameNo with
        | some pageBytes => some pageBytes
        | none => baseDb page

/-! ### 3. Multi-Step Execution Model (`ExecStep` & `ExecTrace`) -/

/--
Correspondence between an abstract `WriteSet` and the encoded `List WalFrame`
written to the WAL during `COMMIT`.
-/
def WriteSetMatchesFrames (ws : WriteSet) (frames : List WalFrame) : Prop :=
  ws.length = frames.length ∧
  ∀ i : Nat, ∀ h1 : i < ws.length, ∀ h2 : i < frames.length,
    (ws[i]'h1).1.1 = (frames[i]'h2).header.pageNumber.toNat ∧
    (ws[i]'h1).2 = (frames[i]'h2).pageData

/--
An in-flight (buffered but not yet synced) `COMMIT` record, capturing the write set
and its valid frame chain buffered past the last synced commit boundary.
-/
structure PendingCommit where
  writeSet : WriteSet
  frames : List WalFrame

/--
Full system state for multi-transaction WAL execution with crashes and recovery.
-/
structure SystemState where
  /-- Immutable base `.db` logical view (WAL-only execution never mutates `.db`). -/
  baseDb : LogicalDb
  /-- Validated WAL header and its 32-byte encoding. -/
  walHeader : WalHeader
  walHeaderBytes : List UInt8
  /-- On-disk `.db-wal` crash-disk state (`durable` + unsynced `pending`). -/
  walDisk : Disk
  /-- Logical pager state (cache, tx mode, rollback snapshot). -/
  pager : PagerState
  /-- Active in-memory WAL index. -/
  walIndex : WalIndex
  /-- Committed frame count known to the active WAL writer. -/
  mxFrame : FrameNo
  /-- Whether the system has crashed and is awaiting `RECOVER`. -/
  crashed : Bool
  /--
  History of committed transactions, including any currently in-flight `COMMIT`
  whose frames have been buffered to `walDisk.pending` prior to `sync()`.
  -/
  committedHistory : TxHistory
  /--
  History of transactions whose `COMMIT` has returned `Ok(())` (post-`sync()`).
  Always a prefix of `committedHistory`.
  -/
  ackedHistory : TxHistory
  /-- Active write transaction's accumulated write set (discarded on ROLLBACK/CRASH). -/
  activeWriteSet : WriteSet
  /-- At most one in-flight `COMMIT` whose frames are buffered in `walDisk.pending`. -/
  inFlight : Option PendingCommit

/-- Initial clean system state with a synced 32-byte WAL header and empty history. -/
def initialSystemState
    (baseDb : LogicalDb)
    (hdr : WalHeader)
    (hdrBytes : List UInt8)
    (capacity : Nat) : SystemState :=
  { baseDb := baseDb
    walHeader := hdr
    walHeaderBytes := hdrBytes
    walDisk := { durable := hdrBytes, pending := [] }
    pager := initialState baseDb capacity hdr.pageSize.toNat
    walIndex := []
    mxFrame := 0
    crashed := false
    committedHistory := []
    ackedHistory := []
    activeWriteSet := []
    inFlight := none }

/-- Recovered WAL-first logical view of a `SystemState`'s durable `.db-wal` image. -/
def recoveredLogicalView (s : SystemState) : LogicalDb :=
  logicalView s.baseDb (recoverWal s.walDisk.durable)

/--
Single-step transition relation `ExecStep` covering:
- `beginRead`, `beginWrite`, `read`, `write`, `rollback`
- `commitBuffer` (writes chained frames to `walDisk.pending` before `sync()`)
- `commitSync` (executes `stepSync` and returns `Ok(())`, advancing `ackedHistory`)
- `commitAtomic` (combined `commitBuffer` + `commitSync` when no crash intervenes)
- `crash` (applies an arbitrary `CrashCut` to `walDisk`, under explicit
  `NoForgedCommitFrame` on any post-crash torn tail)
- `recover` (runs `recoverWal` on `walDisk.durable`, rebuilds `walIndex`,
  resets `pager` to clean idle state, and discards any unrecovered in-flight tx)
-/
inductive ExecStep : SystemState → SystemState → Prop where
  | beginRead {s : SystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      PagerState.beginRead s.pager = .ok p' →
      ExecStep s { s with pager := p' }

  | beginWrite {s : SystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      PagerState.beginWrite s.pager = .ok p' →
      ExecStep s { s with pager := p', activeWriteSet := [] }

  | read {s : SystemState} {p' : PagerState} {page : PageNo} {id : PageSlotId} :
      s.crashed = false →
      s.inFlight = none →
      PagerState.readPage s.pager page (recoveredLogicalView s page) = .ok (p', id) →
      ExecStep s { s with pager := p' }

  | write {s : SystemState} {p' : PagerState} {page : PageNo} {bytes : PageBytes} {id : PageSlotId} :
      s.crashed = false →
      s.inFlight = none →
      PagerState.writePage s.pager page bytes = .ok (p', id) →
      ExecStep s { s with pager := p', activeWriteSet := s.activeWriteSet ++ [(page, bytes)] }

  | rollback {s : SystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      PagerState.rollback s.pager = .ok p' →
      ExecStep s { s with pager := p', activeWriteSet := [] }

  /--
  Phase 1 of `COMMIT`: appends chained WAL frames for `s.activeWriteSet` to
  `walDisk.pending` starting at the synced commit boundary `walDisk.durable.length`,
  before `sync()` has completed. `ackedHistory` is NOT yet updated.
  -/
  | commitBuffer {s : SystemState} {txFrames : List WalFrame} :
      s.crashed = false →
      s.inFlight = none →
      s.pager.mode = .write →
      s.walDisk.pending = [] →
      s.walDisk.durable =
        s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable) →
      txFrames ≠ [] →
      ValidFrameChain s.walHeader
        (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
          (CommittedPrefix s.walDisk.durable))
        txFrames →
      trimToLastCommit txFrames = txFrames →
      WriteSetMatchesFrames s.activeWriteSet txFrames →
      ExecStep s { s with
        walDisk := bufferWalFrames s.walDisk s.walDisk.durable.length txFrames
        committedHistory := s.committedHistory ++ [s.activeWriteSet]
        inFlight := some ⟨s.activeWriteSet, txFrames⟩ }

  /--
  Phase 2 of `COMMIT`: completes `stepSync` on the buffered `inFlight` commit,
  advances `ackedHistory` (signifying `COMMIT` returned `Ok(())`), updates
  `walIndex`, clears `activeWriteSet`, and returns the pager to `idle`.
  -/
  | commitSync {s : SystemState} {pc : PendingCommit} :
      s.crashed = false →
      s.inFlight = some pc →
      ExecStep s { s with
        walDisk := stepSync s.walDisk
        pager := initialState (logicalView s.baseDb (recoverWal (stepSync s.walDisk).durable))
          s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := (recoverWal (stepSync s.walDisk).durable).index
        mxFrame := (recoverWal (stepSync s.walDisk).durable).mxFrame
        ackedHistory := s.committedHistory
        activeWriteSet := []
        inFlight := none }

  /--
  Arbitrary power-loss crash (`CrashCut`) at any point in execution.
  Under the explicit collision-freedom hypothesis `NoForgedCommitFrame`, any
  torn/reordered tail after the last synced commit boundary either:
  - leaves all of an in-flight `COMMIT`'s frames intact (with no forged commit frame
    after them), OR
  - contains no forged commit frame after the previously synced committed prefix.
  -/
  | crash {s : SystemState} (cut : CrashWitness s.walDisk) :
      (match s.inFlight with
       | none => True
       | some pc =>
         (∃ postTail : List UInt8,
            (CrashDisk.recover s.walDisk cut).durable =
              s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable ++ pc.frames) ++ postTail ∧
            NoForgedCommitFrame s.walHeader
              (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
                (CommittedPrefix s.walDisk.durable ++ pc.frames))
              postTail) ∨
         NoForgedCommitFrame s.walHeader
           (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
             (CommittedPrefix s.walDisk.durable))
           ((CrashDisk.recover s.walDisk cut).durable.drop
             (s.walHeaderBytes.length + (encodeWalFrames (CommittedPrefix s.walDisk.durable)).length))) →
      ExecStep s { s with
        walDisk := CrashDisk.recover s.walDisk cut
        pager := initialState s.baseDb s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := []
        mxFrame := 0
        crashed := true
        activeWriteSet := []
        inFlight := none }

  /--
  WAL crash recovery (`RECOVER`): runs `recoverWal` on `walDisk.durable`,
  rebuilds `walIndex` and `mxFrame`, truncates any torn trailing bytes past the
  last committed frame so subsequent commits append cleanly at the commit boundary,
  and aligns `committedHistory` with the recovered committed prefix (never dropping
  any transaction in `ackedHistory`).
  -/
  | recover {s : SystemState} {recoveredHist : TxHistory} :
      s.walDisk.pending = [] →
      IsPrefixOf recoveredHist s.committedHistory →
      IsPrefixOf s.ackedHistory recoveredHist →
      applyWal s.baseDb (CommittedPrefix s.walDisk.durable) = applyHistory s.baseDb recoveredHist →
      ExecStep s { s with
        walDisk := { durable := s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable),
                     pending := [] }
        pager := initialState (logicalView s.baseDb (recoverWal s.walDisk.durable))
          s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := (recoverWal s.walDisk.durable).index
        mxFrame := (recoverWal s.walDisk.durable).mxFrame
        crashed := false
        committedHistory := recoveredHist
        ackedHistory := recoveredHist
        activeWriteSet := []
        inFlight := none }

/-- Multi-step execution trace relation (`ExecTrace`), reflexive-transitive closure of `ExecStep`. -/
inductive ExecTrace : SystemState → SystemState → Prop where
  | refl {s : SystemState} : ExecTrace s s
  | step {s t u : SystemState} : ExecStep s t → ExecTrace t u → ExecTrace s u

end VSqlite.Specs.CrashRefinement
