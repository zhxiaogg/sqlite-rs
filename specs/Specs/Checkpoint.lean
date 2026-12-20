/-
  Human-owned formal specification for Verified WAL Checkpointing (`Specs.Checkpoint`).

  Models the dual-file `(dbDisk, walDisk)` checkpoint protocol and its integration
  into multi-transaction crash-refinement traces (`CkptExecStep` / `CkptExecTrace`).
  Imports `Specs.CrashDisk`, `Specs.WalCodec`, `Specs.PagerState`, `Specs.WalLog`,
  and `Specs.CrashRefinement`.
  Mirrors `crates/vsqlite-core/src/wal/checkpoint.rs` and `crates/vsqlite-core/src/pager/tx.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.CrashDisk
import Specs.WalCodec
import Specs.PagerState
import Specs.WalLog
import Specs.CrashRefinement

namespace VSqlite.Specs.Checkpoint

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState
open VSqlite.Specs.WalLog
open VSqlite.Specs.CrashRefinement

/-! ### 1. Byte-Level `.db` Abstraction & Dual-File State -/

/-- Reads 1-based page `page` from a raw `.db` byte image of fixed `pageSize`. -/
def readDbPage (dbBytes : List UInt8) (pageSize : Nat) (page : PageNo) : Option PageBytes :=
  let offset := (page.1 - 1) * pageSize
  if 0 < pageSize ∧ offset + pageSize ≤ dbBytes.length then
    some ((dbBytes.drop offset).take pageSize)
  else
    none

/-- Logical database view of a raw `.db` byte image. -/
def dbBytesToLogicalDb (dbBytes : List UInt8) (pageSize : Nat) : LogicalDb :=
  fun page => readDbPage dbBytes pageSize page

/-- Dual-file storage state pairing the main `.db` disk with its `.db-wal` disk. -/
structure DualDisk where
  dbDisk : Disk
  walDisk : Disk
  deriving Repr

/--
Recovered WAL-first logical database view of a `DualDisk`:
reads committed WAL frames from `walDisk.durable` via `recoverWal`, falling back
to the durable `.db` image `dbDisk.durable`.
-/
def dualLogicalView (pageSize : Nat) (dd : DualDisk) : LogicalDb :=
  logicalView (dbBytesToLogicalDb dd.dbDisk.durable pageSize) (recoverWal dd.walDisk.durable)

/--
Predicate asserting that every frame in `frames` targets an in-bounds 1-based
page of a `.db` file of length `dbLen` with page size `pageSize`.
-/
def FramesInDbBounds (dbLen pageSize : Nat) (frames : List WalFrame) : Prop :=
  ∀ f, f ∈ frames →
    0 < f.header.pageNumber.toNat ∧
    f.pageData.length = pageSize ∧
    f.header.pageNumber.toNat * pageSize ≤ dbLen

/-! ### 2. Checkpointing Protocol Operations -/

/--
Computes the post-checkpoint WAL header:
- increments `salt1` by 1 (wrapping `UInt32`)
- increments `checkpointSeq` by 1 (wrapping `UInt32`)
- preserves `endian`, `formatVersion`, `pageSize`, and `salt2`
- recomputes the 32-byte WAL header checksum `(checksum1, checksum2)`
-/
def nextCheckpointHeader (hdr : WalHeader) : Except Error WalHeader :=
  let candidate : WalHeader := {
    endian := hdr.endian
    formatVersion := hdr.formatVersion
    pageSize := hdr.pageSize
    checkpointSeq := hdr.checkpointSeq + 1
    salt1 := hdr.salt1 + 1
    salt2 := hdr.salt2
    checksum1 := 0
    checksum2 := 0
  }
  match candidate.computeChecksum with
  | Except.error e => Except.error e
  | Except.ok (c1, c2) =>
    Except.ok { candidate with checksum1 := c1, checksum2 := c2 }

/-- Buffers a single WAL frame's page payload into `dbDisk` at `(pageNumber - 1) * pageSize`. -/
def bufferCheckpointFrame (dbDisk : Disk) (pageSize : Nat) (f : WalFrame) : Disk :=
  stepWrite dbDisk ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData

/-- Buffers a sequence of committed WAL frames into `dbDisk`. -/
def bufferCheckpointFrames (dbDisk : Disk) (pageSize : Nat) : List WalFrame → Disk
  | [] => dbDisk
  | f :: rest => bufferCheckpointFrames (bufferCheckpointFrame dbDisk pageSize f) pageSize rest

/-- Phase 1+2 of checkpointing: buffers committed frames into `dbDisk` and calls `db_file.sync()`. -/
def checkpointDbSync (dbDisk : Disk) (pageSize : Nat) (frames : List WalFrame) : Disk :=
  stepSync (bufferCheckpointFrames dbDisk pageSize frames)

/-- Phase 3a of checkpointing: buffers the new 32-byte WAL header at offset 0 of `walDisk`. -/
def bufferWalHeaderReset (walDisk : Disk) (newHdrBytes : List UInt8) : Disk :=
  stepWrite walDisk 0 newHdrBytes

/-- Phase 3b of checkpointing: syncs `walDisk` after buffering the new 32-byte WAL header. -/
def checkpointWalSync (walDisk : Disk) (newHdrBytes : List UInt8) : Disk :=
  stepSync (bufferWalHeaderReset walDisk newHdrBytes)

/-- Complete, crash-free dual-file checkpoint transformation. -/
def completeCheckpoint (dd : DualDisk) (pageSize : Nat) (frames : List WalFrame)
    (newHdrBytes : List UInt8) : DualDisk :=
  { dbDisk := checkpointDbSync dd.dbDisk pageSize frames
    walDisk := checkpointWalSync dd.walDisk newHdrBytes }

/--
Explicit checksum-integrity hypothesis for a torn 32-byte WAL header write
at offset 0 during Phase 3 of checkpointing:
after crashing during `write_at(0, newHdrBytes)` (after `db.sync()` has already
completed), the recovered `CommittedPrefix` of `walDisk'` is either `[]`
(torn header rejected or new `salt1` invalidates stale frames) or the original
pre-checkpoint committed frames `frames` (write not persisted / old header intact).
-/
def TornWalHeaderSafe (frames : List WalFrame) (walBytes : List UInt8) : Prop :=
  CommittedPrefix walBytes = [] ∨ CommittedPrefix walBytes = frames

/--
Mid-checkpoint phase tracking for crash-safety and multi-step execution traces.
-/
inductive CheckpointPhase where
  /-- No checkpoint in progress. -/
  | idle
  /-- Phase 1: some committed frames buffered in `dbDisk.pending`, `db.sync()` not yet called. -/
  | copyingToDb (frames : List WalFrame)
  /-- Phase 2: `db.sync()` completed; `walDisk` not yet modified. -/
  | afterDbSync (frames : List WalFrame)
  /-- Phase 3: `db.sync()` completed; new 32-byte WAL header buffered in `walDisk.pending`. -/
  | writingWalHeader (frames : List WalFrame) (newHdr : WalHeader) (newHdrBytes : List UInt8)
  deriving Repr

/-! ### 3. Full System State & Traces with Arbitrary Checkpoints -/

/--
Full dual-file system state extending `Specs.CrashRefinement.SystemState` with
`dbDisk : Disk` and `ckptPhase : CheckpointPhase`.
-/
structure CkptSystemState where
  /-- Initial `.db` byte image at the start of the trace (ghost reference for refinement). -/
  initDbBytes : List UInt8
  /-- On-disk main `.db` file (`durable` + unsynced `pending`). -/
  dbDisk : Disk
  /-- Current validated WAL header and its 32-byte encoding. -/
  walHeader : WalHeader
  walHeaderBytes : List UInt8
  /-- On-disk `.db-wal` file (`durable` + unsynced `pending`). -/
  walDisk : Disk
  /-- Logical pager state. -/
  pager : PagerState
  /-- Active in-memory WAL index. -/
  walIndex : WalIndex
  /-- Committed frame count known to the active WAL writer. -/
  mxFrame : FrameNo
  /-- Whether the system has crashed and is awaiting `RECOVER`. -/
  crashed : Bool
  /-- History of committed transactions (including any in-flight `COMMIT`). -/
  committedHistory : TxHistory
  /-- History of acknowledged (`COMMIT` returned `Ok(())`) transactions. -/
  ackedHistory : TxHistory
  /-- Active write transaction's accumulated write set. -/
  activeWriteSet : WriteSet
  /-- At most one in-flight `COMMIT` whose frames are buffered in `walDisk.pending`. -/
  inFlight : Option PendingCommit
  /-- Active checkpoint phase (always `.idle` when a transaction is in flight). -/
  ckptPhase : CheckpointPhase

/-- Initial clean dual-file system state with synced `.db` and synced 32-byte WAL header. -/
def initialCkptSystemState
    (initDbBytes : List UInt8)
    (hdr : WalHeader)
    (hdrBytes : List UInt8)
    (capacity : Nat) : CkptSystemState :=
  let initDb := dbBytesToLogicalDb initDbBytes hdr.pageSize.toNat
  { initDbBytes := initDbBytes
    dbDisk := { durable := initDbBytes, pending := [] }
    walHeader := hdr
    walHeaderBytes := hdrBytes
    walDisk := { durable := hdrBytes, pending := [] }
    pager := initialState initDb capacity hdr.pageSize.toNat
    walIndex := []
    mxFrame := 0
    crashed := false
    committedHistory := []
    ackedHistory := []
    activeWriteSet := []
    inFlight := none
    ckptPhase := .idle }

/-- Recovered WAL-first logical view of a `CkptSystemState`. -/
def ckptRecoveredLogicalView (s : CkptSystemState) : LogicalDb :=
  dualLogicalView s.walHeader.pageSize.toNat ⟨s.dbDisk, s.walDisk⟩

/--
Single-step transition relation `CkptExecStep` covering all transaction operations,
3-phase WAL checkpointing, arbitrary dual-disk crashes (`CrashCut`), and `RECOVER`.
-/
inductive CkptExecStep : CkptSystemState → CkptSystemState → Prop where
  | beginRead {s : CkptSystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      PagerState.beginRead s.pager = .ok p' →
      CkptExecStep s { s with pager := p' }

  | beginWrite {s : CkptSystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      PagerState.beginWrite s.pager = .ok p' →
      CkptExecStep s { s with pager := p', activeWriteSet := [] }

  | read {s : CkptSystemState} {p' : PagerState} {page : PageNo} {id : PageSlotId} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      PagerState.readPage s.pager page (ckptRecoveredLogicalView s page) = .ok (p', id) →
      CkptExecStep s { s with pager := p' }

  | write {s : CkptSystemState} {p' : PagerState} {page : PageNo} {bytes : PageBytes} {id : PageSlotId} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      PagerState.writePage s.pager page bytes = .ok (p', id) →
      CkptExecStep s { s with pager := p', activeWriteSet := s.activeWriteSet ++ [(page, bytes)] }

  | rollback {s : CkptSystemState} {p' : PagerState} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      PagerState.rollback s.pager = .ok p' →
      CkptExecStep s { s with pager := p', activeWriteSet := [] }

  | commitBuffer {s : CkptSystemState} {txFrames : List WalFrame} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      s.pager.mode = .write →
      s.dbDisk.pending = [] →
      s.walDisk.pending = [] →
      s.walDisk.durable =
        s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable) →
      txFrames ≠ [] →
      ValidFrameChain s.walHeader
        (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
          (CommittedPrefix s.walDisk.durable))
        txFrames →
      FramesInDbBounds s.dbDisk.durable.length s.walHeader.pageSize.toNat txFrames →
      trimToLastCommit txFrames = txFrames →
      WriteSetMatchesFrames s.activeWriteSet txFrames →
      CkptExecStep s { s with
        walDisk := bufferWalFrames s.walDisk s.walDisk.durable.length txFrames
        committedHistory := s.committedHistory ++ [s.activeWriteSet]
        inFlight := some ⟨s.activeWriteSet, txFrames⟩ }

  | commitSync {s : CkptSystemState} {pc : PendingCommit} :
      s.crashed = false →
      s.inFlight = some pc →
      s.ckptPhase = .idle →
      CkptExecStep s { s with
        walDisk := stepSync s.walDisk
        pager := initialState
          (dualLogicalView s.walHeader.pageSize.toNat ⟨s.dbDisk, stepSync s.walDisk⟩)
          s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := (recoverWal (stepSync s.walDisk).durable).index
        mxFrame := (recoverWal (stepSync s.walDisk).durable).mxFrame
        ackedHistory := s.committedHistory
        activeWriteSet := []
        inFlight := none }

  /-- Checkpoint Phase 1: buffer committed WAL frames into `dbDisk.pending` (before `db.sync()`). -/
  | checkpointCopyToDb {s : CkptSystemState} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .idle →
      s.pager.mode = .idle →
      s.dbDisk.pending = [] →
      s.walDisk.pending = [] →
      CommittedPrefix s.walDisk.durable ≠ [] →
      CkptExecStep s { s with
        dbDisk := bufferCheckpointFrames s.dbDisk s.walHeader.pageSize.toNat
          (CommittedPrefix s.walDisk.durable)
        ckptPhase := .copyingToDb (CommittedPrefix s.walDisk.durable) }

  /-- Checkpoint Phase 2: execute `db_file.sync()` durability barrier before touching `.db-wal`. -/
  | checkpointDbSync {s : CkptSystemState} {frames : List WalFrame} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .copyingToDb frames →
      CkptExecStep s { s with
        dbDisk := stepSync s.dbDisk
        ckptPhase := .afterDbSync frames }

  /-- Checkpoint Phase 3a: write new 32-byte WAL header (`salt1 + 1`, `checkpointSeq + 1`) at offset 0. -/
  | checkpointWriteWalHeader {s : CkptSystemState} {frames : List WalFrame}
      {newHdr : WalHeader} {newHdrBytes : List UInt8} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .afterDbSync frames →
      nextCheckpointHeader s.walHeader = Except.ok newHdr →
      encodeWalHeader newHdr = Except.ok newHdrBytes →
      CkptExecStep s { s with
        walDisk := bufferWalHeaderReset s.walDisk newHdrBytes
        ckptPhase := .writingWalHeader frames newHdr newHdrBytes }

  /-- Checkpoint Phase 3b: execute `wal_file.sync()` and clear `walIndex` / `mxFrame`. -/
  | checkpointWalSync {s : CkptSystemState} {frames : List WalFrame}
      {newHdr : WalHeader} {newHdrBytes : List UInt8} :
      s.crashed = false →
      s.inFlight = none →
      s.ckptPhase = .writingWalHeader frames newHdr newHdrBytes →
      CkptExecStep s { s with
        walHeader := newHdr
        walHeaderBytes := newHdrBytes
        walDisk := stepSync s.walDisk
        pager := initialState
          (dbBytesToLogicalDb s.dbDisk.durable newHdr.pageSize.toNat)
          s.pager.slots.length newHdr.pageSize.toNat
        walIndex := []
        mxFrame := 0
        ckptPhase := .idle }

  /--
  Arbitrary dual-disk power-loss crash (`CrashCut` on both `dbDisk` and `walDisk`)
  at ANY point in execution — including mid-commit and all 3 checkpoint phases.
  -/
  | crash {s : CkptSystemState}
      (dbCut : CrashWitness s.dbDisk) (walCut : CrashWitness s.walDisk) :
      (match s.inFlight with
       | none => True
       | some pc =>
         (∃ postTail : List UInt8,
            (CrashDisk.recover s.walDisk walCut).durable =
              s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable ++ pc.frames) ++ postTail ∧
            NoForgedCommitFrame s.walHeader
              (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
                (CommittedPrefix s.walDisk.durable ++ pc.frames))
              postTail) ∨
         NoForgedCommitFrame s.walHeader
           (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
             (CommittedPrefix s.walDisk.durable))
           ((CrashDisk.recover s.walDisk walCut).durable.drop
             (s.walHeaderBytes.length + (encodeWalFrames (CommittedPrefix s.walDisk.durable)).length))) →
      (match s.ckptPhase with
       | .writingWalHeader frames _ _ =>
         TornWalHeaderSafe frames (CrashDisk.recover s.walDisk walCut).durable
       | _ => True) →
      CkptExecStep s { s with
        dbDisk := CrashDisk.recover s.dbDisk dbCut
        walDisk := CrashDisk.recover s.walDisk walCut
        pager := initialState
          (dbBytesToLogicalDb (CrashDisk.recover s.dbDisk dbCut).durable s.walHeader.pageSize.toNat)
          s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := []
        mxFrame := 0
        crashed := true
        activeWriteSet := []
        inFlight := none
        ckptPhase := .idle }

  /--
  WAL crash recovery (`RECOVER`): runs `recoverWal` on `walDisk.durable`,
  rebuilds `walIndex` and `mxFrame`, resets `walHeader`/`walHeaderBytes` if a
  post-checkpoint header survived, cleans trailing bytes past the committed prefix,
  and aligns `committedHistory` with the recovered committed prefix.
  -/
  | recover {s : CkptSystemState} {recoveredHist : TxHistory}
      {hdr' : WalHeader} {hdrBytes' : List UInt8} :
      s.dbDisk.pending = [] →
      s.walDisk.pending = [] →
      s.ckptPhase = .idle →
      encodeWalHeader hdr' = Except.ok hdrBytes' →
      hdr'.pageSize = s.walHeader.pageSize →
      ValidFrameChain hdr' (hdr'.checksum1, hdr'.checksum2) (CommittedPrefix s.walDisk.durable) →
      IsPrefixOf recoveredHist s.committedHistory →
      IsPrefixOf s.ackedHistory recoveredHist →
      dualLogicalView s.walHeader.pageSize.toNat ⟨s.dbDisk, s.walDisk⟩ =
        applyHistory (dbBytesToLogicalDb s.initDbBytes s.walHeader.pageSize.toNat) recoveredHist →
      CkptExecStep s { s with
        walHeader := hdr'
        walHeaderBytes := hdrBytes'
        walDisk := { durable := hdrBytes' ++ encodeWalFrames (CommittedPrefix s.walDisk.durable),
                     pending := [] }
        pager := initialState
          (dualLogicalView s.walHeader.pageSize.toNat ⟨s.dbDisk, s.walDisk⟩)
          s.pager.slots.length s.walHeader.pageSize.toNat
        walIndex := (recoverWal s.walDisk.durable).index
        mxFrame := (recoverWal s.walDisk.durable).mxFrame
        crashed := false
        committedHistory := recoveredHist
        ackedHistory := recoveredHist
        activeWriteSet := []
        inFlight := none
        ckptPhase := .idle }

/-- Multi-step execution trace with checkpoints (`CkptExecTrace`). -/
inductive CkptExecTrace : CkptSystemState → CkptSystemState → Prop where
  | refl {s : CkptSystemState} : CkptExecTrace s s
  | step {s t u : CkptSystemState} : CkptExecStep s t → CkptExecTrace t u → CkptExecTrace s u

end VSqlite.Specs.Checkpoint
