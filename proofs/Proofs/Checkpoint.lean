/-
  Kernel-checked Lean 4 proofs for Verified WAL Checkpointing (`Proofs.Checkpoint`).

  Proves with 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, kernel-only axioms
  (`propext`, `Classical.choice`, `Quot.sound`):
  1. `salt_increment_invalidates_stale_frames`
  2. `checkpoint_preserves_logical_db`
  3. `checkpoint_crash_safe`
  4. `crash_refinement_with_checkpoint`
-/
import Specs.Checkpoint
import Proofs.CrashDisk
import Proofs.WalCodec
import Proofs.WalCommit
import Proofs.WalRecovery

namespace VSqlite.Proofs.Checkpoint

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState
open VSqlite.Specs.WalLog
open VSqlite.Specs.CrashRefinement
open VSqlite.Specs.Checkpoint
open VSqlite.Proofs.CrashDisk
open VSqlite.Proofs.WalCodec
open VSqlite.Proofs.WalCommit
open VSqlite.Proofs.WalRecovery

/-! ### 1. Byte-Level `.db` Write & `applyWal` Lemmas -/

private theorem applyWrite_in_bounds_eq (file : List Byte) (offset : Nat) (bytes : List Byte)
    (hle : offset + bytes.length ≤ file.length) :
    applyWrite file offset bytes =
      file.take offset ++ bytes ++ file.drop (offset + bytes.length) := by
  cases bytes with
  | nil =>
    simp only [applyWrite, List.append_nil, List.length_nil, Nat.add_zero]
    exact (List.take_append_drop offset file).symm
  | cons b bs =>
    simp only [applyWrite, extend]
    have hsub : offset + (b :: bs).length - file.length = 0 := by omega
    rw [hsub, List.replicate_zero, List.append_nil]

private theorem applyWrite_in_bounds_length (file : List Byte) (offset : Nat) (bytes : List Byte)
    (hle : offset + bytes.length ≤ file.length) :
    (applyWrite file offset bytes).length = file.length := by
  rw [applyWrite_in_bounds_eq file offset bytes hle]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem slice_eq_of_getElem {α : Type} (xs ys : List α)
    (hlen : xs.length = ys.length)
    (hget : ∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 = ys[i]'h2) :
    xs = ys :=
  List.ext_getElem hlen (fun i h1 h2 => hget i h1 h2)

private theorem getElem_applyWrite_in_bounds (file : List Byte) (offset : Nat) (bytes : List Byte)
    (hle : offset + bytes.length ≤ file.length)
    (i : Nat) (hi : i < (applyWrite file offset bytes).length) :
    (applyWrite file offset bytes)[i]'hi =
      if h1 : i < offset then
        file[i]'(by omega)
      else if h2 : i < offset + bytes.length then
        bytes[i - offset]'(by omega)
      else
        file[i]'(by
          have hfl := applyWrite_in_bounds_length file offset bytes hle
          omega) := by
  have heq := applyWrite_in_bounds_eq file offset bytes hle
  have hfl := applyWrite_in_bounds_length file offset bytes hle
  have htakeLen : (file.take offset).length = offset := by
    rw [List.length_take]; omega
  have hleftLen : (file.take offset ++ bytes).length = offset + bytes.length := by
    rw [List.length_append, htakeLen]
  have hi' : i < (file.take offset ++ bytes ++ file.drop (offset + bytes.length)).length := by
    rw [← heq]; exact hi
  have hstep : (applyWrite file offset bytes)[i]'hi =
      (file.take offset ++ bytes ++ file.drop (offset + bytes.length))[i]'hi' := by
    congr 1
  rw [hstep]
  split
  · rename_i h1
    have h1' : i < (file.take offset ++ bytes).length := by omega
    rw [List.getElem_append_left h1']
    have h1'' : i < (file.take offset).length := by omega
    rw [List.getElem_append_left h1'', List.getElem_take]
  · rename_i h1
    split
    · rename_i h2
      have h2' : i < (file.take offset ++ bytes).length := by omega
      rw [List.getElem_append_left h2']
      have hge : (file.take offset).length ≤ i := by omega
      rw [List.getElem_append_right hge]
      simp [htakeLen]
    · rename_i h2
      have hge : (file.take offset ++ bytes).length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1
      omega

private theorem readDbPage_applyWrite_same
    (dbBytes : List Byte) (pageSize pageNo : Nat) (pageData : List Byte)
    (hps : 0 < pageSize) (hp : 0 < pageNo)
    (hlen : pageData.length = pageSize)
    (hbounds : pageNo * pageSize ≤ dbBytes.length) :
    readDbPage (applyWrite dbBytes ((pageNo - 1) * pageSize) pageData) pageSize ⟨pageNo, hp⟩ =
      some pageData := by
  have hle : (pageNo - 1) * pageSize + pageData.length ≤ dbBytes.length := by
    rw [hlen]
    have hmul : (pageNo - 1) * pageSize + pageSize = pageNo * pageSize := by
      cases pageNo with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    omega
  have hlenW := applyWrite_in_bounds_length dbBytes ((pageNo - 1) * pageSize) pageData hle
  unfold readDbPage
  dsimp only
  have hcond : 0 < pageSize ∧ (pageNo - 1) * pageSize + pageSize ≤
      (applyWrite dbBytes ((pageNo - 1) * pageSize) pageData).length := by
    rw [hlenW]
    exact ⟨hps, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  congr 1
  apply slice_eq_of_getElem
  · rw [List.length_take, List.length_drop, hlenW, hlen]
    omega
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_drop]
    have hidx : (pageNo - 1) * pageSize + i < (applyWrite dbBytes ((pageNo - 1) * pageSize) pageData).length := by
      rw [hlenW]; omega
    rw [getElem_applyWrite_in_bounds dbBytes ((pageNo - 1) * pageSize) pageData hle _ hidx]
    have hn1 : ¬ ((pageNo - 1) * pageSize + i < (pageNo - 1) * pageSize) := by omega
    have hlt2 : (pageNo - 1) * pageSize + i < (pageNo - 1) * pageSize + pageData.length := by omega
    simp only [hn1, ↓reduceDIte, hlt2]
    congr 1
    omega

private theorem readDbPage_applyWrite_other
    (dbBytes : List Byte) (pageSize pageNo : Nat) (bytes : List Byte) (page : PageNo)
    (hp : 0 < pageNo)
    (hlen : bytes.length ≤ pageSize)
    (hbounds : pageNo * pageSize ≤ dbBytes.length)
    (hne : pageNo ≠ page.1) :
    readDbPage (applyWrite dbBytes ((pageNo - 1) * pageSize) bytes) pageSize page =
      readDbPage dbBytes pageSize page := by
  have hle : (pageNo - 1) * pageSize + bytes.length ≤ dbBytes.length := by
    have hmul : (pageNo - 1) * pageSize + pageSize = pageNo * pageSize := by
      cases pageNo with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    omega
  have hlenW := applyWrite_in_bounds_length dbBytes ((pageNo - 1) * pageSize) bytes hle
  unfold readDbPage
  dsimp only
  rw [hlenW]
  split
  · rename_i hcond
    rcases hcond with ⟨hps, hpb⟩
    congr 1
    apply slice_eq_of_getElem
    · rw [List.length_take, List.length_drop, List.length_take, List.length_drop, hlenW]
    · intro i h1 h2
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      have hiLt : i < pageSize := by
        rw [List.length_take] at h2
        exact Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)
      have hidx : (page.1 - 1) * pageSize + i < (applyWrite dbBytes ((pageNo - 1) * pageSize) bytes).length := by
        rw [hlenW]; omega
      rw [getElem_applyWrite_in_bounds dbBytes ((pageNo - 1) * pageSize) bytes hle _ hidx]
      by_cases hlt : page.1 < pageNo
      · have h1' : (page.1 - 1) * pageSize + i < (pageNo - 1) * pageSize := by
          have : page.1 ≤ pageNo - 1 := by omega
          have hmul : page.1 * pageSize ≤ (pageNo - 1) * pageSize := Nat.mul_le_mul_right pageSize this
          have hstep : (page.1 - 1) * pageSize + pageSize ≤ page.1 * pageSize ∨ page.1 = 0 := by
            cases hpx : page.1 with
            | zero => right; rfl
            | succ k => left; simp [Nat.add_mul]
          rcases hstep with hle' | hz
          · omega
          · rw [hz] at hmul ⊢
            have : 1 ≤ pageNo - 1 := by omega
            have : 1 * pageSize ≤ (pageNo - 1) * pageSize := Nat.mul_le_mul_right pageSize this
            omega
        simp only [h1', ↓reduceDIte]
      · have hgt : pageNo < page.1 := by omega
        have hge : pageNo * pageSize ≤ (page.1 - 1) * pageSize := by
          have : pageNo ≤ page.1 - 1 := by omega
          exact Nat.mul_le_mul_right pageSize this
        have hmul : (pageNo - 1) * pageSize + pageSize = pageNo * pageSize := by
          cases pageNo with
          | zero => omega
          | succ k => simp [Nat.add_mul]
        have hn1 : ¬ ((page.1 - 1) * pageSize + i < (pageNo - 1) * pageSize) := by omega
        have hn2 : ¬ ((page.1 - 1) * pageSize + i < (pageNo - 1) * pageSize + bytes.length) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
  · rfl

private theorem dbBytesToLogicalDb_applyWrite_frame
    (dbBytes : List Byte) (pageSize : Nat) (f : WalFrame)
    (hps : 0 < pageSize)
    (hp : 0 < f.header.pageNumber.toNat)
    (hlen : f.pageData.length = pageSize)
    (hbounds : f.header.pageNumber.toNat * pageSize ≤ dbBytes.length) :
    dbBytesToLogicalDb
        (applyWrite dbBytes ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData)
        pageSize =
      applyWalFrame (dbBytesToLogicalDb dbBytes pageSize) f := by
  funext page
  unfold dbBytesToLogicalDb applyWalFrame
  by_cases heq : f.header.pageNumber.toNat = page.1
  · have hbeq : (f.header.pageNumber.toNat == page.1) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte]
    have hpageEq : page = ⟨f.header.pageNumber.toNat, hp⟩ := by
      cases page; simp at heq; subst heq; rfl
    rw [hpageEq]
    exact readDbPage_applyWrite_same dbBytes pageSize f.header.pageNumber.toNat f.pageData
      hps hp hlen hbounds
  · have hbeq : (f.header.pageNumber.toNat == page.1) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact readDbPage_applyWrite_other dbBytes pageSize f.header.pageNumber.toNat f.pageData page
      hp (by omega) hbounds heq

private theorem bufferCheckpointFrames_durable (dbDisk : Disk) (pageSize : Nat) (frames : List WalFrame) :
    (bufferCheckpointFrames dbDisk pageSize frames).durable = dbDisk.durable := by
  induction frames generalizing dbDisk with
  | nil => rfl
  | cons f rest ih => exact ih _

private theorem checkpointDbSync_spec
    (dbDisk : Disk) (pageSize : Nat) (frames : List WalFrame)
    (hpending : dbDisk.pending = [])
    (hps : 0 < pageSize)
    (hbounds : FramesInDbBounds dbDisk.durable.length pageSize frames) :
    (checkpointDbSync dbDisk pageSize frames).durable.length = dbDisk.durable.length ∧
    dbBytesToLogicalDb (checkpointDbSync dbDisk pageSize frames).durable pageSize =
      applyWal (dbBytesToLogicalDb dbDisk.durable pageSize) frames := by
  have haux : ∀ (base : List Byte) (ops : List Op) (fs : List WalFrame),
      FramesInDbBounds (ops.foldl applyOp base).length pageSize fs →
      ((bufferCheckpointFrames { durable := base, pending := ops } pageSize fs).pending.foldl
        applyOp base).length = (ops.foldl applyOp base).length ∧
      dbBytesToLogicalDb
        ((bufferCheckpointFrames { durable := base, pending := ops } pageSize fs).pending.foldl
          applyOp base) pageSize =
        applyWal (dbBytesToLogicalDb (ops.foldl applyOp base) pageSize) fs := by
    intro base ops fs
    induction fs generalizing ops with
    | nil =>
      intro _
      exact ⟨rfl, rfl⟩
    | cons f rest ih =>
      intro hb
      have hf := hb f (by simp)
      rcases hf with ⟨hp, hlen, hfb⟩
      simp only [bufferCheckpointFrames, bufferCheckpointFrame, stepWrite, applyWal, List.foldl_cons]
      have hstepEq : (ops ++ [Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData]).foldl
          applyOp base =
          applyWrite (ops.foldl applyOp base) ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData := by
        rw [List.foldl_append]; rfl
      have hle : (f.header.pageNumber.toNat - 1) * pageSize + f.pageData.length ≤
          (ops.foldl applyOp base).length := by
        rw [hlen]
        have hmul : (f.header.pageNumber.toNat - 1) * pageSize + pageSize =
            f.header.pageNumber.toNat * pageSize := by
          cases hpn : f.header.pageNumber.toNat with
          | zero => omega
          | succ k => simp [Nat.add_mul]
        omega
      have hlenStep : ((ops ++ [Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData]).foldl
          applyOp base).length = (ops.foldl applyOp base).length := by
        rw [hstepEq]
        exact applyWrite_in_bounds_length _ _ _ hle
      have hrestBounds : FramesInDbBounds
          ((ops ++ [Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData]).foldl
            applyOp base).length pageSize rest := by
        rw [hlenStep]
        intro g hg
        exact hb g (by simp [hg])
      obtain ⟨hrestLen, hrestView⟩ := ih (ops ++ [Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData]) hrestBounds
      refine ⟨by rw [hrestLen, hlenStep], ?_⟩
      rw [hrestView, hstepEq]
      rw [dbBytesToLogicalDb_applyWrite_frame _ pageSize f hps hp hlen hfb]
      rfl
  unfold checkpointDbSync stepSync
  rw [bufferCheckpointFrames_durable]
  have hdiskEq : dbDisk = { durable := dbDisk.durable, pending := [] } := by
    cases dbDisk; simp at hpending; subst hpending; rfl
  rw [hdiskEq]
  exact haux dbDisk.durable [] frames hbounds

private theorem applyWal_eq_of_agree_outside
    (db1 db2 : LogicalDb) (frames : List WalFrame)
    (hagree : ∀ page : PageNo, (∀ f, f ∈ frames → f.header.pageNumber.toNat ≠ page.1) →
      db1 page = db2 page) :
    applyWal db1 frames = applyWal db2 frames := by
  induction frames generalizing db1 db2 with
  | nil =>
    funext page
    exact hagree page (by simp)
  | cons f rest ih =>
    simp only [applyWal, List.foldl_cons]
    apply ih (applyWalFrame db1 f) (applyWalFrame db2 f)
    intro page hnotin
    unfold applyWalFrame
    by_cases heq : f.header.pageNumber.toNat = page.1
    · simp [heq]
    · have hbeq : (f.header.pageNumber.toNat == page.1) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      apply hagree page
      intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hmem
      · exact heq
      · exact hnotin g hmem

theorem applyWal_idempotent (db : LogicalDb) (frames : List WalFrame) :
    applyWal (applyWal db frames) frames = applyWal db frames := by
  apply applyWal_eq_of_agree_outside
  intro page hnotin
  induction frames generalizing db with
  | nil => rfl
  | cons f rest ih =>
    change applyWal (applyWalFrame db f) rest page = db page
    have h1 := ih (applyWalFrame db f) (fun g hg => hnotin g (by simp [hg]))
    rw [h1]
    have hne : f.header.pageNumber.toNat ≠ page.1 := hnotin f (by simp)
    have hbeq : (f.header.pageNumber.toNat == page.1) = false := beq_eq_false_iff_ne.mpr hne
    simp [applyWalFrame, hbeq]

/-! ### 2. Theorem 3 (`salt_increment_invalidates_stale_frames`) -/

theorem uint32_add_one_ne (x : UInt32) : x + 1 ≠ x := by
  intro h
  have hnat : (x + 1).toNat = x.toNat := congrArg UInt32.toNat h
  rw [UInt32.toNat_add] at hnat
  have hx : x.toNat < 2 ^ 32 := x.toFin.isLt
  change (x.toNat + 1) % 2 ^ 32 = x.toNat at hnat
  omega

theorem nextCheckpointHeader_props (hdr newHdr : WalHeader)
    (hnext : nextCheckpointHeader hdr = Except.ok newHdr) :
    newHdr.endian = hdr.endian ∧
    newHdr.formatVersion = hdr.formatVersion ∧
    newHdr.pageSize = hdr.pageSize ∧
    newHdr.checkpointSeq = hdr.checkpointSeq + 1 ∧
    newHdr.salt1 = hdr.salt1 + 1 ∧
    newHdr.salt2 = hdr.salt2 ∧
    newHdr.salt1 ≠ hdr.salt1 := by
  unfold nextCheckpointHeader at hnext
  dsimp only at hnext
  cases hck : ({
    endian := hdr.endian
    formatVersion := hdr.formatVersion
    pageSize := hdr.pageSize
    checkpointSeq := hdr.checkpointSeq + 1
    salt1 := hdr.salt1 + 1
    salt2 := hdr.salt2
    checksum1 := 0
    checksum2 := 0
  } : WalHeader).computeChecksum with
  | error e => simp [hck] at hnext
  | ok pair =>
    rcases pair with ⟨c1, c2⟩
    simp only [hck, Except.ok.injEq] at hnext
    subst hnext
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, uint32_add_one_ne hdr.salt1⟩

/--
**Theorem 3 (`salt_increment_invalidates_stale_frames`):**
After `nextCheckpointHeader` increments `salt1` by 1 (wrapping `UInt32`):
1. No non-empty list of pre-checkpoint valid frames satisfies `ValidFrameChain`
   under the new header `newHdr`.
2. Any on-disk WAL starting with `newHdrBytes` followed by pre-checkpoint encoded
   frames and any trailing bytes has `CommittedPrefix = []`.
-/
theorem salt_increment_invalidates_stale_frames
    (hdr newHdr : WalHeader) (newHdrBytes : List UInt8)
    (prev : UInt32 × UInt32) (f : WalFrame) (rest : List WalFrame)
    (tail : List UInt8)
    (hnext : nextCheckpointHeader hdr = Except.ok newHdr)
    (henc : encodeWalHeader newHdr = Except.ok newHdrBytes)
    (hfValid : ValidFrame hdr prev f) :
    (∀ prev', ¬ ValidFrameChain newHdr prev' (f :: rest)) ∧
    CommittedPrefix (newHdrBytes ++ encodeWalFrames (f :: rest) ++ tail) = [] := by
  obtain ⟨_, _, hps, _, _, _, hsaltNe⟩ := nextCheckpointHeader_props hdr newHdr hnext
  rcases hfValid with ⟨hfLen, hfPage, hfSalt1, hfSalt2, _⟩
  refine ⟨?_, ?_⟩
  · intro prev' hchain
    rcases hchain with ⟨⟨_, _, hnewSalt, _, _⟩, _⟩
    exact hsaltNe (hnewSalt.symm.trans hfSalt1)
  · have hcp := committedPrefix_of_valid_chain_append newHdr newHdrBytes []
        (encodeWalFrames (f :: rest) ++ tail) henc trivial
    have hcp' : CommittedPrefix (newHdrBytes ++ (encodeWalFrames (f :: rest) ++ tail)) =
        trimToLastCommit (decodeValidFramesAux newHdr (walFrameSize newHdr.pageSize.toNat)
          (by simp only [walFrameSize, walFrameHeaderSize]; omega)
          (newHdr.checksum1, newHdr.checksum2) (encodeWalFrames (f :: rest) ++ tail)) := by
      simpa [encodeWalFrames, chainChecksum] using hcp
    rw [List.append_assoc, hcp']
    have hpos : 0 < walFrameSize newHdr.pageSize.toNat := by
      simp only [walFrameSize, walFrameHeaderSize]; omega
    have hauxNil : decodeValidFramesAux newHdr (walFrameSize newHdr.pageSize.toNat) hpos
        (newHdr.checksum1, newHdr.checksum2) (encodeWalFrames (f :: rest) ++ tail) = [] := by
      rw [decodeValidFramesAux]
      split
      · rename_i hlenBytes
        dsimp only
        have hfEnc : encodeWalFrames (f :: rest) ++ tail =
            encodeWalFrameHeader f.header ++ (f.pageData ++ (encodeWalFrames rest ++ tail)) := by
          simp [encodeWalFrames, encodeWalFrame, List.append_assoc]
        have hfhLen : (encodeWalFrameHeader f.header).length = walFrameHeaderSize :=
          encodeWalFrameHeader_length f.header
        have htakeFh : ((encodeWalFrames (f :: rest) ++ tail).take (walFrameSize newHdr.pageSize.toNat)).take
            walFrameHeaderSize = encodeWalFrameHeader f.header := by
          rw [List.take_take, Nat.min_eq_left (by simp [walFrameSize])]
          rw [hfEnc, List.take_append_of_le_length (by omega), ← hfhLen, List.take_length]
        rw [htakeFh, walFrameHeader_roundtrip f.header]
        have hsaltFalse : (f.header.salt1 == newHdr.salt1) = false :=
          beq_eq_false_iff_ne.mpr (by rw [hfSalt1]; exact hsaltNe.symm)
        simp [hsaltFalse]
      · rfl
    rw [hauxNil]
    rfl

private theorem checkpointWalSync_durable
    (walDisk : Disk) (hdrBytes body newHdrBytes : List Byte)
    (hpending : walDisk.pending = [])
    (hdur : walDisk.durable = hdrBytes ++ body)
    (h1 : hdrBytes.length = walHeaderSize)
    (h2 : newHdrBytes.length = walHeaderSize) :
    (checkpointWalSync walDisk newHdrBytes).durable = newHdrBytes ++ body := by
  unfold checkpointWalSync bufferWalHeaderReset stepSync stepWrite
  rw [hpending, List.nil_append]
  simp only [List.foldl_cons, List.foldl_nil, applyOp, hdur]
  have hle : 0 + newHdrBytes.length ≤ (hdrBytes ++ body).length := by
    simp [h1, h2]
  rw [applyWrite_in_bounds_eq (hdrBytes ++ body) 0 newHdrBytes hle]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, h2]
  rw [List.drop_append_of_le_length (by omega), ← h1, List.drop_length, List.nil_append]

/-! ### 3. Theorem 1 (`checkpoint_preserves_logical_db`) -/

/--
**Theorem 1 (`checkpoint_preserves_logical_db`):**
Completing a dual-file checkpoint (`db_file.sync()` followed by `salt1` bump +
`wal_file.sync()`) preserves the exact `LogicalDb` view while leaving
`CommittedPrefix wal' = []`.
-/
theorem checkpoint_preserves_logical_db
    (dd : DualDisk) (hdr newHdr : WalHeader) (hdrBytes newHdrBytes : List UInt8)
    (frames : List WalFrame) (tail : List UInt8)
    (hdbPend : dd.dbDisk.pending = [])
    (hwalPend : dd.walDisk.pending = [])
    (hwalDur : dd.walDisk.durable = hdrBytes ++ encodeWalFrames frames ++ tail)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hnext : nextCheckpointHeader hdr = Except.ok newHdr)
    (hencNew : encodeWalHeader newHdr = Except.ok newHdrBytes)
    (hps : 0 < hdr.pageSize.toNat)
    (hne : frames ≠ [])
    (hvalid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) frames)
    (htrim : trimToLastCommit frames = frames)
    (hnoForged : NoForgedCommitFrame hdr (chainChecksum (hdr.checksum1, hdr.checksum2) frames) tail)
    (hbounds : FramesInDbBounds dd.dbDisk.durable.length hdr.pageSize.toNat frames) :
    let dd' := completeCheckpoint dd hdr.pageSize.toNat frames newHdrBytes
    CommittedPrefix dd'.walDisk.durable = [] ∧
    dualLogicalView hdr.pageSize.toNat dd' = dualLogicalView hdr.pageSize.toNat dd := by
  dsimp only
  cases frames with
  | nil => exact absurd rfl hne
  | cons f rest =>
    have hhdrLen : hdrBytes.length = walHeaderSize := encodeWalHeader_ok_length hdr hdrBytes henc
    have hnewHdrLen : newHdrBytes.length = walHeaderSize := encodeWalHeader_ok_length newHdr newHdrBytes hencNew
    have hwalDur' : (checkpointWalSync dd.walDisk newHdrBytes).durable =
        newHdrBytes ++ encodeWalFrames (f :: rest) ++ tail := by
      have h := checkpointWalSync_durable dd.walDisk hdrBytes (encodeWalFrames (f :: rest) ++ tail)
        newHdrBytes hwalPend (by rw [hwalDur, List.append_assoc]) hhdrLen hnewHdrLen
      simpa [List.append_assoc] using h
    have hcommNew : CommittedPrefix (checkpointWalSync dd.walDisk newHdrBytes).durable = [] := by
      rw [hwalDur']
      exact (salt_increment_invalidates_stale_frames hdr newHdr newHdrBytes
        (hdr.checksum1, hdr.checksum2) f rest tail hnext hencNew hvalid.1).2
    have hcommOld : CommittedPrefix dd.walDisk.durable = f :: rest := by
      rw [hwalDur]
      rw [committedPrefix_of_valid_chain_append hdr hdrBytes (f :: rest) tail henc hvalid]
      rw [trimToLastCommit_append_of_no_commit (f :: rest) _ hnoForged]
      exact htrim
    obtain ⟨_, hdbView⟩ := checkpointDbSync_spec dd.dbDisk hdr.pageSize.toNat (f :: rest)
      hdbPend hps hbounds
    refine ⟨hcommNew, ?_⟩
    unfold dualLogicalView completeCheckpoint
    dsimp only
    rw [recover_matches_committed_prefix, recover_matches_committed_prefix]
    rw [hcommNew, hcommOld, hdbView]
    rfl

/-! ### 4. Theorem 2 (`checkpoint_crash_safe`) -/

private theorem recover_empty_pending_ckpt (disk : Disk) (hpending : disk.pending = [])
    (cut : CrashWitness disk) :
    (VSqlite.Specs.CrashDisk.recover disk cut).durable = disk.durable := by
  rcases cut with ⟨sel, torn, app, hsub, htear, hperm⟩
  rw [hpending] at hsub
  have hsel : sel = [] := List.sublist_nil.mp hsub
  subst hsel
  cases htear
  have happ : app = [] := (List.Perm.nil_eq hperm).symm
  subst happ
  rfl

private theorem bufferCheckpointFrames_mem_pending_aux
    (dbDisk : Disk) (pageSize : Nat) (frames : List WalFrame) :
    ∀ op, op ∈ (bufferCheckpointFrames dbDisk pageSize frames).pending →
      op ∈ dbDisk.pending ∨
      ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData := by
  induction frames generalizing dbDisk with
  | nil => intro op hop; exact Or.inl hop
  | cons f rest ih =>
    intro op hop
    simp only [bufferCheckpointFrames] at hop
    rcases ih (bufferCheckpointFrame dbDisk pageSize f) op hop with hprev | ⟨g, hg, rfl⟩
    · simp only [bufferCheckpointFrame, stepWrite, List.mem_append, List.mem_singleton] at hprev
      rcases hprev with h0 | rfl
      · exact Or.inl h0
      · exact Or.inr ⟨f, by simp, rfl⟩
    · exact Or.inr ⟨g, by simp [hg], rfl⟩

private theorem bufferCheckpointFrames_mem_pending
    (dbDisk : Disk) (pageSize : Nat) (frames : List WalFrame)
    (hinit : ∀ op, op ∈ dbDisk.pending →
      ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData) :
    ∀ op, op ∈ (bufferCheckpointFrames dbDisk pageSize frames).pending →
      ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData := by
  intro op hop
  rcases bufferCheckpointFrames_mem_pending_aux dbDisk pageSize frames op hop with h0 | h1
  · exact hinit op h0
  · exact h1

private theorem crashActions_preserve_outside_pages
    (dbBytes : List Byte) (pageSize : Nat) (frames : List WalFrame)
    (actions : List CrashAction)
    (hbounds : FramesInDbBounds dbBytes.length pageSize frames)
    (hact : ∀ a, a ∈ actions →
      ∃ f persisted, f ∈ frames ∧
        a = Sum.inr ⟨(f.header.pageNumber.toNat - 1) * pageSize, f.pageData, persisted⟩) :
    (actions.foldl applyCrashAction dbBytes).length = dbBytes.length ∧
    ∀ page : PageNo, (∀ f, f ∈ frames → f.header.pageNumber.toNat ≠ page.1) →
      readDbPage (actions.foldl applyCrashAction dbBytes) pageSize page =
        readDbPage dbBytes pageSize page := by
  induction actions generalizing dbBytes with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨f, persisted, hfMem, haEq⟩ := hact a (by simp)
    obtain ⟨hp, hfLen, hfb⟩ := hbounds f hfMem
    have hstepEq : applyCrashAction dbBytes a =
        applyWrite dbBytes ((f.header.pageNumber.toNat - 1) * pageSize) (f.pageData.take persisted) := by
      rw [haEq]; rfl
    simp only [List.foldl_cons, hstepEq]
    have htakeLen : (f.pageData.take persisted).length ≤ pageSize := by
      rw [List.length_take, hfLen]; exact Nat.min_le_right _ _
    have hle : (f.header.pageNumber.toNat - 1) * pageSize + (f.pageData.take persisted).length ≤ dbBytes.length := by
      have hmul : (f.header.pageNumber.toNat - 1) * pageSize + pageSize =
          f.header.pageNumber.toNat * pageSize := by
        cases hpn : f.header.pageNumber.toNat with
        | zero => omega
        | succ k => simp [Nat.add_mul]
      omega
    have hlen1 := applyWrite_in_bounds_length dbBytes ((f.header.pageNumber.toNat - 1) * pageSize)
      (f.pageData.take persisted) hle
    have hbounds1 : FramesInDbBounds
        (applyWrite dbBytes ((f.header.pageNumber.toNat - 1) * pageSize) (f.pageData.take persisted)).length
        pageSize frames := by
      rw [hlen1]; exact hbounds
    obtain ⟨hlenRest, hagreeRest⟩ := ih
      (applyWrite dbBytes ((f.header.pageNumber.toNat - 1) * pageSize) (f.pageData.take persisted))
      hbounds1 (fun x hx => hact x (by simp [hx]))
    refine ⟨by rw [hlenRest, hlen1], fun page hnotin => ?_⟩
    rw [hagreeRest page hnotin]
    exact readDbPage_applyWrite_other dbBytes pageSize f.header.pageNumber.toNat
      (f.pageData.take persisted) page hp htakeLen hfb (hnotin f hfMem)

private theorem tornList_to_actions_from_frames
    (pageSize : Nat) (frames : List WalFrame)
    (ops : List Op) (actions : List CrashAction)
    (hops : ∀ op, op ∈ ops →
      ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData)
    (htear : TornList ops actions) :
    ∀ a, a ∈ actions →
      ∃ f persisted, f ∈ frames ∧
        a = Sum.inr ⟨(f.header.pageNumber.toNat - 1) * pageSize, f.pageData, persisted⟩ := by
  induction htear with
  | nil => intro a ha; simp at ha
  | @cons op0 _ _ _ ht hrest ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · obtain ⟨f, hfMem, heq⟩ := hops op0 (by simp)
      rw [heq] at ht
      cases ht with
      | write _ _ persisted =>
        exact ⟨f, persisted, hfMem, rfl⟩
    · exact ih (fun op hop => hops op (by simp [hop])) a hmem

/--
**Theorem 2 (`checkpoint_crash_safe`):**
A dual-disk `CrashCut` (`dbCut : CrashWitness`, `walCut : CrashWitness`) at ANY
phase of checkpointing followed by `recoverWal` recovers the exact pre-checkpoint
committed `LogicalDb`:
1. **Phase 1 (`copyingToDb`):** Crash mid-`.db`-write before `db_file.sync()`
   (arbitrary reordering and tearing of `.db` page writes, `.db-wal` untouched).
2. **Phase 2 (`afterDbSync`):** Crash between `db_file.sync()` and WAL header write.
3. **Phase 3 (`writingWalHeader`):** Crash during WAL header write at offset 0
   (including torn WAL headers under `TornWalHeaderSafe`).
-/
theorem checkpoint_crash_safe
    (dbDisk₀ walDisk₀ : Disk) (pageSize : Nat) (frames : List WalFrame)
    (newHdrBytes : List UInt8)
    (hdbPend : dbDisk₀.pending = [])
    (hwalPend : walDisk₀.pending = [])
    (hps : 0 < pageSize)
    (hcomm : CommittedPrefix walDisk₀.durable = frames)
    (hbounds : FramesInDbBounds dbDisk₀.durable.length pageSize frames) :
    let preDb := dualLogicalView pageSize ⟨dbDisk₀, walDisk₀⟩
    -- Phase 1: crash mid-.db-write before db.sync()
    (let db1 := bufferCheckpointFrames dbDisk₀ pageSize frames
     ∀ (dbCut : CrashWitness db1) (walCut : CrashWitness walDisk₀),
       dualLogicalView pageSize ⟨VSqlite.Specs.CrashDisk.recover db1 dbCut,
         VSqlite.Specs.CrashDisk.recover walDisk₀ walCut⟩ = preDb) ∧
    -- Phase 2: crash after db.sync(), before WAL header write
    (let db2 := checkpointDbSync dbDisk₀ pageSize frames
     ∀ (dbCut : CrashWitness db2) (walCut : CrashWitness walDisk₀),
       dualLogicalView pageSize ⟨VSqlite.Specs.CrashDisk.recover db2 dbCut,
         VSqlite.Specs.CrashDisk.recover walDisk₀ walCut⟩ = preDb) ∧
    -- Phase 3: crash during WAL header write at offset 0 before wal.sync()
    (let db2 := checkpointDbSync dbDisk₀ pageSize frames
     let wal3 := bufferWalHeaderReset walDisk₀ newHdrBytes
     ∀ (dbCut : CrashWitness db2) (walCut : CrashWitness wal3),
       TornWalHeaderSafe frames (VSqlite.Specs.CrashDisk.recover wal3 walCut).durable →
       dualLogicalView pageSize ⟨VSqlite.Specs.CrashDisk.recover db2 dbCut,
         VSqlite.Specs.CrashDisk.recover wal3 walCut⟩ = preDb) := by
  dsimp only
  have hpreEq : dualLogicalView pageSize ⟨dbDisk₀, walDisk₀⟩ =
      applyWal (dbBytesToLogicalDb dbDisk₀.durable pageSize) frames := by
    unfold dualLogicalView
    rw [recover_matches_committed_prefix, hcomm]
  refine ⟨?_, ?_, ?_⟩
  · -- Phase 1: mid-.db-write before db.sync()
    intro dbCut walCut
    have hwalDur := recover_empty_pending_ckpt walDisk₀ hwalPend walCut
    rw [hpreEq]
    unfold dualLogicalView
    rw [hwalDur, recover_matches_committed_prefix, hcomm]
    have hdbDur0 : (bufferCheckpointFrames dbDisk₀ pageSize frames).durable = dbDisk₀.durable :=
      bufferCheckpointFrames_durable dbDisk₀ pageSize frames
    have hpendMem := bufferCheckpointFrames_mem_pending dbDisk₀ pageSize frames
      (by intro op hop; rw [hdbPend] at hop; simp at hop)
    rcases dbCut with ⟨sel, torn, app, hsub, htear, hperm⟩
    have hselMem : ∀ op, op ∈ sel →
        ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData :=
      fun op hop => hpendMem op (hsub.subset hop)
    have htornMem := tornList_to_actions_from_frames pageSize frames sel torn hselMem htear
    have happMem : ∀ a, a ∈ app →
        ∃ f persisted, f ∈ frames ∧
          a = Sum.inr ⟨(f.header.pageNumber.toNat - 1) * pageSize, f.pageData, persisted⟩ :=
      fun a ha => htornMem a (hperm.symm.subset ha)
    simp only [VSqlite.Specs.CrashDisk.recover, hdbDur0]
    obtain ⟨_, hagree⟩ := crashActions_preserve_outside_pages dbDisk₀.durable pageSize frames app hbounds happMem
    exact applyWal_eq_of_agree_outside _ _ frames hagree
  · -- Phase 2: after db.sync(), before WAL salt bump
    intro dbCut walCut
    have hdb2Pend : (checkpointDbSync dbDisk₀ pageSize frames).pending = [] := rfl
    have hdb2Dur := recover_empty_pending_ckpt _ hdb2Pend dbCut
    have hwalDur := recover_empty_pending_ckpt walDisk₀ hwalPend walCut
    obtain ⟨_, hdb2View⟩ := checkpointDbSync_spec dbDisk₀ pageSize frames hdbPend hps hbounds
    rw [hpreEq]
    unfold dualLogicalView
    rw [hdb2Dur, hwalDur, recover_matches_committed_prefix, hcomm, hdb2View]
    exact applyWal_idempotent _ _
  · -- Phase 3: during WAL header write at offset 0 before wal.sync()
    intro dbCut walCut htornSafe
    have hdb2Pend : (checkpointDbSync dbDisk₀ pageSize frames).pending = [] := rfl
    have hdb2Dur := recover_empty_pending_ckpt _ hdb2Pend dbCut
    obtain ⟨_, hdb2View⟩ := checkpointDbSync_spec dbDisk₀ pageSize frames hdbPend hps hbounds
    rw [hpreEq]
    unfold dualLogicalView
    rw [hdb2Dur, recover_matches_committed_prefix, hdb2View]
    rcases htornSafe with hnil | hsame
    · rw [hnil]; rfl
    · rw [hsame]; exact applyWal_idempotent _ _

/-! ### 5. Theorem 4 (`crash_refinement_with_checkpoint`) -/

private theorem applyWriteSet_eq_applyWal_ckpt (db : LogicalDb) (ws : WriteSet) (frames : List WalFrame)
    (hmatch : WriteSetMatchesFrames ws frames) :
    applyWriteSet db ws = applyWal db frames := by
  rcases hmatch with ⟨hlen, hpts⟩
  induction ws generalizing frames db with
  | nil =>
    cases frames with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons entry rest ih =>
    cases frames with
    | nil => simp at hlen
    | cons f frest =>
      simp only [applyWriteSet, applyWal, List.foldl_cons]
      have h0 := hpts 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hstep : applyPageWrite db entry = applyWalFrame db f := by
        funext page
        simp [applyPageWrite, applyWalFrame, h0.1, h0.2]
      rw [hstep]
      apply ih (applyWalFrame db f) frest
      · simp at hlen; exact hlen
      · intro i h1 h2
        have hi := hpts (i + 1) (by simp [h1]) (by simp [h2])
        simpa using hi

private theorem applyHistory_snoc_ckpt (db : LogicalDb) (h : TxHistory) (ws : WriteSet) :
    applyHistory db (h ++ [ws]) = applyWriteSet (applyHistory db h) ws := by
  simp [applyHistory, List.foldl_append]

private theorem noForgedCommitFrame_nil_ckpt (hdr : WalHeader) (prev : UInt32 × UInt32) :
    NoForgedCommitFrame hdr prev [] := by
  dsimp only [NoForgedCommitFrame]
  intro f hf
  exfalso
  rw [decodeValidFramesAux] at hf
  split at hf
  · rename_i hle
    simp only [List.length_nil, walFrameSize, walFrameHeaderSize] at hle
    omega
  · simp at hf

private theorem bufferWalFrames_writes_after_ckpt (disk : Disk) (bound offset : Nat)
    (frames : List WalFrame)
    (hoff : bound ≤ offset)
    (hdisk : ∀ op, op ∈ disk.pending → WriteAtOrAfter bound op) :
    ∀ op, op ∈ (bufferWalFrames disk offset frames).pending → WriteAtOrAfter bound op := by
  induction frames generalizing disk offset with
  | nil => exact hdisk
  | cons f rest ih =>
    apply ih (bufferWalFrame disk offset f) (offset + (encodeWalFrame f).length) (by omega)
    intro op hop
    simp only [bufferWalFrame, stepWrite, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hprev | rfl) | rfl
    · exact hdisk op hprev
    · exact hoff
    · simp only [WriteAtOrAfter]; omega

private theorem bufferWalFrames_durable_ckpt (disk : Disk) (offset : Nat) (frames : List WalFrame) :
    (bufferWalFrames disk offset frames).durable = disk.durable := by
  induction frames generalizing disk offset with
  | nil => rfl
  | cons f rest ih => exact ih _ _

private theorem bufferWalFrames_stepSync_ckpt (durable : List Byte) (frames : List WalFrame) :
    (stepSync (bufferWalFrames { durable := durable, pending := [] } durable.length frames)).durable =
      durable ++ encodeWalFrames frames := by
  have happlyEnd : ∀ (file bytes : List Byte), applyWrite file file.length bytes = file ++ bytes := by
    intro file bytes
    cases bytes with
    | nil => simp [applyWrite]
    | cons b bs =>
      simp only [applyWrite, extend]
      have hsub : file.length + (b :: bs).length - file.length = (b :: bs).length := by omega
      rw [hsub, List.take_left]
      have hdrop : (file ++ List.replicate (b :: bs).length 0).drop (file.length + (b :: bs).length) = [] := by
        apply List.drop_eq_nil_of_le; simp
      rw [hdrop, List.append_nil]
  have hfold : ∀ (d : List Byte) (ops : List Op) (fs : List WalFrame),
      (bufferWalFrames { durable := d, pending := ops } (ops.foldl applyOp d).length fs).pending.foldl
        applyOp d =
      (ops.foldl applyOp d) ++ encodeWalFrames fs := by
    intro d ops fs
    induction fs generalizing ops with
    | nil => simp [bufferWalFrames, encodeWalFrames]
    | cons f rest ih =>
      simp only [bufferWalFrames, bufferWalFrame, stepWrite]
      have h1 : (ops ++ [Op.write (ops.foldl applyOp d).length (encodeWalFrameHeader f.header)]).foldl
          applyOp d = (ops.foldl applyOp d) ++ encodeWalFrameHeader f.header := by
        rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil, applyOp]; exact happlyEnd _ _
      have h2 : (ops ++ [Op.write (ops.foldl applyOp d).length (encodeWalFrameHeader f.header)] ++
          [Op.write ((ops.foldl applyOp d).length + walFrameHeaderSize) f.pageData]).foldl
          applyOp d = (ops.foldl applyOp d) ++ encodeWalFrame f := by
        rw [List.foldl_append, h1]; simp only [List.foldl_cons, List.foldl_nil, applyOp]
        have hlen : ((ops.foldl applyOp d) ++ encodeWalFrameHeader f.header).length =
            (ops.foldl applyOp d).length + walFrameHeaderSize := by
          simp [encodeWalFrameHeader_length]
        rw [← hlen, happlyEnd]; simp [encodeWalFrame, List.append_assoc]
      have hlen2 : (ops.foldl applyOp d).length + (encodeWalFrame f).length =
          ((ops ++ [Op.write (ops.foldl applyOp d).length (encodeWalFrameHeader f.header)] ++
            [Op.write ((ops.foldl applyOp d).length + walFrameHeaderSize) f.pageData]).foldl
            applyOp d).length := by
        rw [h2, List.length_append]
      rw [hlen2, ih, h2]; simp [encodeWalFrames, List.append_assoc]
  simp only [stepSync]
  rw [bufferWalFrames_durable_ckpt]
  simpa using hfold durable [] frames

private theorem committedPrefix_of_parts
    (hdr : WalHeader) (hdrBytes : List UInt8) (existing : List WalFrame) (tail : List UInt8)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hvalid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing)
    (htrim : trimToLastCommit existing = existing)
    (hnoForged : NoForgedCommitFrame hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) tail) :
    CommittedPrefix (hdrBytes ++ encodeWalFrames existing ++ tail) = existing := by
  rw [committedPrefix_of_valid_chain_append hdr hdrBytes existing tail henc hvalid]
  rw [trimToLastCommit_append_of_no_commit existing _ hnoForged]
  exact htrim

private theorem disk_eq_of_pending_nil (d : Disk) (h : d.pending = []) :
    d = { durable := d.durable, pending := [] } := by
  cases d with
  | mk dur pend =>
    simp at h
    subst h
    rfl

private def CkptStateInv (initDbBytes : List UInt8) (pageSize : Nat) (s : CkptSystemState) : Prop :=
  s.initDbBytes = initDbBytes ∧
  s.walHeader.pageSize.toNat = pageSize ∧
  0 < pageSize ∧
  s.dbDisk.durable.length = initDbBytes.length ∧
  encodeWalHeader s.walHeader = Except.ok s.walHeaderBytes ∧
  ∃ (H' : TxHistory),
    IsPrefixOf H' s.committedHistory ∧
    IsPrefixOf s.ackedHistory H' ∧
    dualLogicalView pageSize ⟨s.dbDisk, s.walDisk⟩ =
      applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' ∧
    FramesInDbBounds initDbBytes.length pageSize (CommittedPrefix s.walDisk.durable) ∧
    (s.inFlight = none → s.ckptPhase = .idle → s.dbDisk.pending = [] ∧ s.walDisk.pending = []) ∧
    (s.crashed = false → s.inFlight = none → s.committedHistory = H' ∧ s.ackedHistory = H') ∧
    -- In-flight COMMIT invariant
    (∀ pc : PendingCommit, s.inFlight = some pc →
      ∃ existing : List WalFrame,
        s.ckptPhase = .idle ∧
        s.dbDisk.pending = [] ∧
        s.walDisk.durable = s.walHeaderBytes ++ encodeWalFrames existing ∧
        ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2) existing ∧
        trimToLastCommit existing = existing ∧
        FramesInDbBounds initDbBytes.length pageSize existing ∧
        s.walDisk = bufferWalFrames { durable := s.walDisk.durable, pending := [] }
          s.walDisk.durable.length pc.frames ∧
        s.committedHistory = H' ++ [pc.writeSet] ∧
        s.ackedHistory = H' ∧
        pc.frames ≠ [] ∧
        ValidFrameChain s.walHeader (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2) existing) pc.frames ∧
        FramesInDbBounds initDbBytes.length pageSize pc.frames ∧
        trimToLastCommit pc.frames = pc.frames ∧
        WriteSetMatchesFrames pc.writeSet pc.frames) ∧
    -- Phase 1 (`copyingToDb`) invariant
    (∀ frames : List WalFrame, s.ckptPhase = .copyingToDb frames →
      s.inFlight = none ∧
      s.walDisk.pending = [] ∧
      CommittedPrefix s.walDisk.durable = frames ∧
      frames ≠ [] ∧
      ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2) frames ∧
      (∃ body : List Byte, s.walDisk.durable = s.walHeaderBytes ++ encodeWalFrames frames ++ body) ∧
      s.dbDisk = bufferCheckpointFrames { durable := s.dbDisk.durable, pending := [] } pageSize frames) ∧
    -- Phase 2 (`afterDbSync`) invariant
    (∀ frames : List WalFrame, s.ckptPhase = .afterDbSync frames →
      s.inFlight = none ∧
      s.dbDisk.pending = [] ∧
      s.walDisk.pending = [] ∧
      CommittedPrefix s.walDisk.durable = frames ∧
      frames ≠ [] ∧
      ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2) frames ∧
      (∃ body : List Byte, s.walDisk.durable = s.walHeaderBytes ++ encodeWalFrames frames ++ body) ∧
      dbBytesToLogicalDb s.dbDisk.durable pageSize =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H') ∧
    -- Phase 3 (`writingWalHeader`) invariant
    (∀ frames newHdr newHdrBytes, s.ckptPhase = .writingWalHeader frames newHdr newHdrBytes →
      s.inFlight = none ∧
      s.dbDisk.pending = [] ∧
      CommittedPrefix s.walDisk.durable = frames ∧
      frames ≠ [] ∧
      ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2) frames ∧
      nextCheckpointHeader s.walHeader = Except.ok newHdr ∧
      encodeWalHeader newHdr = Except.ok newHdrBytes ∧
      (∃ body : List Byte, s.walDisk.durable = s.walHeaderBytes ++ encodeWalFrames frames ++ body) ∧
      s.walDisk = bufferWalHeaderReset { durable := s.walDisk.durable, pending := [] } newHdrBytes ∧
      dbBytesToLogicalDb s.dbDisk.durable pageSize =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H') ∧
    -- Well-formed WAL durable image whenever not crashed and not in writingWalHeader
    (s.crashed = false → s.ckptPhase = .idle → s.inFlight = none →
      ∃ (existing : List WalFrame) (tail : List Byte),
        s.walDisk.durable = s.walHeaderBytes ++ encodeWalFrames existing ++ tail ∧
        ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2) existing ∧
        trimToLastCommit existing = existing ∧
        NoForgedCommitFrame s.walHeader (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2) existing) tail)

private theorem ckptStateInv_initial
    (initDbBytes : List UInt8) (hdr : WalHeader) (hdrBytes : List UInt8) (capacity : Nat)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hps : 0 < hdr.pageSize.toNat) :
    CkptStateInv initDbBytes hdr.pageSize.toNat
      (initialCkptSystemState initDbBytes hdr hdrBytes capacity) := by
  have hcomm0 : CommittedPrefix hdrBytes = [] := by
    have h := committedPrefix_of_parts hdr hdrBytes [] [] henc trivial rfl
      (noForgedCommitFrame_nil_ckpt hdr _)
    simpa [encodeWalFrames] using h
  refine ⟨rfl, rfl, hps, rfl, henc, [], isPrefixOf_refl [], isPrefixOf_refl [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dualLogicalView initialCkptSystemState
    dsimp only
    rw [recover_matches_committed_prefix, hcomm0]
    rfl
  · simp [initialCkptSystemState, hcomm0, FramesInDbBounds]
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro pc h; simp [initialCkptSystemState] at h
  · intro fs h; simp [initialCkptSystemState] at h
  · intro fs h; simp [initialCkptSystemState] at h
  · intro fs nh nhb h; simp [initialCkptSystemState] at h
  · intro _ _ _
    exact ⟨[], [], by simp [initialCkptSystemState, encodeWalFrames], trivial, rfl,
      noForgedCommitFrame_nil_ckpt hdr _⟩

private theorem ckptStateInv_step
    {initDbBytes : List UInt8} {pageSize : Nat} {s s' : CkptSystemState}
    (hinv : CkptStateInv initDbBytes pageSize s)
    (hstep : CkptExecStep s s') :
    CkptStateInv initDbBytes pageSize s' := by
  rcases hinv with ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
    hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  cases hstep with
  | beginRead hnc hnf hci _ =>
    exact ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
      hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  | beginWrite hnc hnf hci _ =>
    exact ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
      hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  | read hnc hnf hci _ =>
    exact ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
      hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  | write hnc hnf hci _ =>
    exact ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
      hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  | rollback hnc hnf hci _ =>
    exact ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H', hprefComm, hprefAck,
      hview, hcommBounds, hnoPend, hclean, hinFlight, hph1, hph2, hph3, hwf⟩
  | commitBuffer hnc hnf hci hmode hdbP hwalP hwalExact htxNe htxValid htxBounds htxTrim htxMatch =>
    rename_i txFrames
    obtain ⟨hcommEq, hackEq⟩ := hclean hnc hnf
    obtain ⟨existing, tail, hdurEq, hexValid, hexTrim, hexNoForged⟩ := hwf hnc hci hnf
    have hcommEx : CommittedPrefix s.walDisk.durable = existing := by
      rw [hdurEq]
      exact committedPrefix_of_parts s.walHeader s.walHeaderBytes existing tail henc hexValid hexTrim hexNoForged
    have hbufDur : (bufferWalFrames s.walDisk s.walDisk.durable.length txFrames).durable = s.walDisk.durable :=
      bufferWalFrames_durable_ckpt _ _ _
    have htxBounds' : FramesInDbBounds initDbBytes.length pageSize txFrames := by
      simpa [hdbLen, hpsEq] using htxBounds
    refine ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H',
      isPrefixOf_trans hprefComm ⟨[s.activeWriteSet], rfl⟩, hprefAck,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [dualLogicalView, hbufDur] using hview
    · simpa [hbufDur] using hcommBounds
    · intro h; simp at h
    · intro _ h; simp at h
    · intro pc hpc
      simp only [Option.some.injEq] at hpc
      subst hpc
      refine ⟨existing, hci, hdbP, ?_, hexValid, hexTrim, ?_, ?_, ?_, hackEq,
        htxNe, ?_, htxBounds', htxTrim, htxMatch⟩
      · rw [hbufDur, ← hcommEx]; exact hwalExact
      · rw [← hcommEx]; exact hcommBounds
      · dsimp only
        rw [hbufDur]
        exact congrArg (fun d => bufferWalFrames d s.walDisk.durable.length txFrames)
          (disk_eq_of_pending_nil s.walDisk hwalP)
      · rw [hcommEq]
      · rw [← hcommEx]; exact htxValid
    · intro fs h; simp [hci] at h
    · intro fs h; simp [hci] at h
    · intro fs nh nhb h; simp [hci] at h
    · intro _ _ h; simp at h
  | commitSync hnc hinf hci =>
    rename_i pc
    obtain ⟨existing, _, hdbP, hwalExact, hexValid, hexTrim, hexBounds, hwalBuf,
      hcommEq, hackEq, hpcNe, hpcValid, hpcBounds, hpcTrim, hpcMatch⟩ := hinFlight pc hinf
    have hsyncDur : (stepSync s.walDisk).durable =
        s.walHeaderBytes ++ encodeWalFrames (existing ++ pc.frames) := by
      rw [hwalBuf, bufferWalFrames_stepSync_ckpt, hwalExact, List.append_assoc, encodeWalFrames_append]
    have hvalidBoth : ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2)
        (existing ++ pc.frames) :=
      (validFrameChain_append _ _ _ _).mpr ⟨hexValid, hpcValid⟩
    have htrimBoth : trimToLastCommit (existing ++ pc.frames) = existing ++ pc.frames :=
      trimToLastCommit_append_of_commit_tail existing pc.frames hpcNe hpcTrim
    have hcommSync : CommittedPrefix (stepSync s.walDisk).durable = existing ++ pc.frames := by
      rw [hsyncDur]
      have h := committedPrefix_of_parts s.walHeader s.walHeaderBytes (existing ++ pc.frames) []
        henc hvalidBoth htrimBoth (noForgedCommitFrame_nil_ckpt _ _)
      simpa using h
    have hcommOld : CommittedPrefix s.walDisk.durable = existing := by
      rw [hwalExact]
      have h := committedPrefix_of_parts s.walHeader s.walHeaderBytes existing []
        henc hexValid hexTrim (noForgedCommitFrame_nil_ckpt _ _)
      simpa using h
    have hviewNew : dualLogicalView pageSize ⟨s.dbDisk, stepSync s.walDisk⟩ =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) (H' ++ [pc.writeSet]) := by
      unfold dualLogicalView at hview ⊢
      rw [recover_matches_committed_prefix, hcommSync, applyWal_append]
      rw [recover_matches_committed_prefix, hcommOld] at hview
      rw [hview, applyHistory_snoc_ckpt, applyWriteSet_eq_applyWal_ckpt _ pc.writeSet pc.frames hpcMatch]
    have hboundsBoth : FramesInDbBounds initDbBytes.length pageSize (existing ++ pc.frames) := by
      intro f hf
      simp only [List.mem_append] at hf
      rcases hf with h1 | h2
      · exact hexBounds f h1
      · exact hpcBounds f h2
    refine ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H' ++ [pc.writeSet],
      by rw [hcommEq]; exact isPrefixOf_refl _,
      by rw [hcommEq]; exact isPrefixOf_refl _,
      hviewNew,
      by rw [hcommSync]; exact hboundsBoth,
      fun _ _ => ⟨hdbP, rfl⟩,
      fun _ _ => ⟨hcommEq, hcommEq⟩,
      fun _ h => by simp at h,
      fun _ h => by simp [hci] at h,
      fun _ h => by simp [hci] at h,
      fun _ _ _ h => by simp [hci] at h,
      fun _ _ _ => ⟨existing ++ pc.frames, [], by simpa using hsyncDur, hvalidBoth, htrimBoth,
        noForgedCommitFrame_nil_ckpt _ _⟩⟩
  | checkpointCopyToDb hnc hnf hci hmode hdbP hwalP hcommNe =>
    obtain ⟨hcommEq, hackEq⟩ := hclean hnc hnf
    obtain ⟨existing, tail, hdurEq, hexValid, hexTrim, hexNoForged⟩ := hwf hnc hci hnf
    have hcommEx : CommittedPrefix s.walDisk.durable = existing := by
      rw [hdurEq]
      exact committedPrefix_of_parts s.walHeader s.walHeaderBytes existing tail henc hexValid hexTrim hexNoForged
    have hbufDur : (bufferCheckpointFrames s.dbDisk s.walHeader.pageSize.toNat
        (CommittedPrefix s.walDisk.durable)).durable = s.dbDisk.durable :=
      bufferCheckpointFrames_durable _ _ _
    have hdiskEq : s.dbDisk = { durable := s.dbDisk.durable, pending := [] } :=
      disk_eq_of_pending_nil s.dbDisk hdbP
    refine ⟨hinitDb, hpsEq, hpsPos, by rw [hbufDur]; exact hdbLen, henc, H',
      hprefComm, hprefAck,
      by simpa [dualLogicalView, hbufDur] using hview,
      hcommBounds,
      fun _ h => by simp at h,
      fun _ _ => ⟨hcommEq, hackEq⟩,
      fun _ h => by simp [hnf] at h,
      fun fs hfs => ?_,
      fun _ h => by simp at h,
      fun _ _ _ h => by simp at h,
      fun _ h _ => by simp at h⟩
    simp only [CheckpointPhase.copyingToDb.injEq] at hfs
    subst hfs
    refine ⟨hnf, hwalP, rfl, hcommNe, by rw [hcommEx]; exact hexValid,
      ⟨tail, by rw [hcommEx]; exact hdurEq⟩, ?_⟩
    dsimp only
    rw [hbufDur, hpsEq]
    exact congrArg (fun d => bufferCheckpointFrames d pageSize (CommittedPrefix s.walDisk.durable))
      hdiskEq
  | checkpointDbSync hnc hnf hphase =>
    rename_i frames
    obtain ⟨_, hwalP, hcommFs, hfsNe, hfsValid, ⟨body, hwalBody⟩, hdbBuf⟩ := hph1 frames hphase
    obtain ⟨hcommEq, hackEq⟩ := hclean hnc hnf
    have hboundsFs : FramesInDbBounds s.dbDisk.durable.length pageSize frames := by
      rw [hdbLen, ← hcommFs]; exact hcommBounds
    have hsyncEq : stepSync s.dbDisk =
        checkpointDbSync { durable := s.dbDisk.durable, pending := [] } pageSize frames := by
      unfold checkpointDbSync; rw [← hdbBuf]
    obtain ⟨hlenSync, hviewSync⟩ := checkpointDbSync_spec
      { durable := s.dbDisk.durable, pending := [] } pageSize frames rfl hpsPos hboundsFs
    rw [← hsyncEq] at hlenSync hviewSync
    have hdbViewH' : dbBytesToLogicalDb (stepSync s.dbDisk).durable pageSize =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
      rw [hviewSync]
      unfold dualLogicalView at hview
      rw [recover_matches_committed_prefix, hcommFs] at hview
      exact hview
    have hviewAfter : dualLogicalView pageSize ⟨stepSync s.dbDisk, s.walDisk⟩ =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
      unfold dualLogicalView
      rw [recover_matches_committed_prefix, hcommFs, hviewSync, applyWal_idempotent]
      unfold dualLogicalView at hview
      rw [recover_matches_committed_prefix, hcommFs] at hview
      exact hview
    refine ⟨hinitDb, hpsEq, hpsPos, by rw [hlenSync]; exact hdbLen, henc, H',
      hprefComm, hprefAck, hviewAfter, hcommBounds,
      fun _ h => by simp at h,
      fun _ _ => ⟨hcommEq, hackEq⟩,
      fun _ h => by simp [hnf] at h,
      fun _ h => by simp at h,
      fun fs hfs => ?_,
      fun _ _ _ h => by simp at h,
      fun _ h _ => by simp at h⟩
    simp only [CheckpointPhase.afterDbSync.injEq] at hfs
    subst hfs
    exact ⟨hnf, rfl, hwalP, hcommFs, hfsNe, hfsValid, ⟨body, hwalBody⟩, hdbViewH'⟩
  | checkpointWriteWalHeader hnc hnf hphase hnext hencNew =>
    rename_i frames newHdr newHdrBytes
    obtain ⟨_, hdbP, hwalP, hcommFs, hfsNe, hfsValid, ⟨body, hwalBody⟩, hdbViewH'⟩ := hph2 frames hphase
    obtain ⟨hcommEq, hackEq⟩ := hclean hnc hnf
    have hwalDur : (bufferWalHeaderReset s.walDisk newHdrBytes).durable = s.walDisk.durable := rfl
    have hwalDiskEq : s.walDisk = { durable := s.walDisk.durable, pending := [] } :=
      disk_eq_of_pending_nil s.walDisk hwalP
    refine ⟨hinitDb, hpsEq, hpsPos, hdbLen, henc, H',
      hprefComm, hprefAck,
      by simpa [dualLogicalView, hwalDur] using hview,
      by simpa [hwalDur] using hcommBounds,
      fun _ h => by simp at h,
      fun _ _ => ⟨hcommEq, hackEq⟩,
      fun _ h => by simp [hnf] at h,
      fun _ h => by simp at h,
      fun _ h => by simp at h,
      fun fs nh nhb h => ?_,
      fun _ h _ => by simp at h⟩
    simp only [CheckpointPhase.writingWalHeader.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨hnf, hdbP, by rw [hwalDur]; exact hcommFs, hfsNe, hfsValid, hnext, hencNew,
      ⟨body, by rw [hwalDur]; exact hwalBody⟩, ?_, hdbViewH'⟩
    dsimp only
    rw [hwalDur]
    exact congrArg (fun d => bufferWalHeaderReset d newHdrBytes) hwalDiskEq
  | checkpointWalSync hnc hnf hphase =>
    rename_i frames newHdr newHdrBytes
    obtain ⟨_, hdbP, hcommFs, hfsNe, hfsValid, hnext, hencNew, ⟨body, hwalBody⟩, hwalBuf, hdbViewH'⟩ :=
      hph3 frames newHdr newHdrBytes hphase
    obtain ⟨hcommEq, hackEq⟩ := hclean hnc hnf
    obtain ⟨_, _, hpsNew, _, _, _, _⟩ := nextCheckpointHeader_props s.walHeader newHdr hnext
    have hhdrLen : s.walHeaderBytes.length = walHeaderSize :=
      encodeWalHeader_ok_length s.walHeader s.walHeaderBytes henc
    have hnewHdrLen : newHdrBytes.length = walHeaderSize :=
      encodeWalHeader_ok_length newHdr newHdrBytes hencNew
    have hsyncDur : (stepSync s.walDisk).durable = newHdrBytes ++ encodeWalFrames frames ++ body := by
      have hsyncEq : stepSync s.walDisk =
          checkpointWalSync { durable := s.walDisk.durable, pending := [] } newHdrBytes := by
        unfold checkpointWalSync; rw [← hwalBuf]
      rw [hsyncEq]
      have h := checkpointWalSync_durable { durable := s.walDisk.durable, pending := [] }
        s.walHeaderBytes (encodeWalFrames frames ++ body) newHdrBytes rfl
        (by rw [hwalBody, List.append_assoc]) hhdrLen hnewHdrLen
      simpa [List.append_assoc] using h
    have hcommNew : CommittedPrefix (stepSync s.walDisk).durable = [] := by
      cases frames with
      | nil => exact absurd rfl hfsNe
      | cons f rest =>
        rw [hsyncDur]
        exact (salt_increment_invalidates_stale_frames s.walHeader newHdr newHdrBytes
          (s.walHeader.checksum1, s.walHeader.checksum2) f rest body hnext hencNew hfsValid.1).2
    have hviewNew : dualLogicalView pageSize ⟨s.dbDisk, stepSync s.walDisk⟩ =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
      unfold dualLogicalView
      rw [recover_matches_committed_prefix, hcommNew]
      exact hdbViewH'
    have hnoForgedBody : NoForgedCommitFrame newHdr (newHdr.checksum1, newHdr.checksum2)
        (encodeWalFrames frames ++ body) := by
      cases frames with
      | nil => exact absurd rfl hfsNe
      | cons f rest =>
        obtain ⟨_, _, _, _, _, _, hsaltNe⟩ := nextCheckpointHeader_props s.walHeader newHdr hnext
        rcases hfsValid.1 with ⟨_, _, hfSalt1, _, _⟩
        dsimp only [NoForgedCommitFrame]
        intro g hg
        exfalso
        rw [decodeValidFramesAux] at hg
        split at hg
        · rename_i hlenBytes
          have hfEnc : encodeWalFrames (f :: rest) ++ body =
              encodeWalFrameHeader f.header ++ (f.pageData ++ (encodeWalFrames rest ++ body)) := by
            simp [encodeWalFrames, encodeWalFrame, List.append_assoc]
          have hfhLen : (encodeWalFrameHeader f.header).length = walFrameHeaderSize :=
            encodeWalFrameHeader_length f.header
          have htakeFh : ((encodeWalFrames (f :: rest) ++ body).take (walFrameSize newHdr.pageSize.toNat)).take
              walFrameHeaderSize = encodeWalFrameHeader f.header := by
            rw [List.take_take, Nat.min_eq_left (by simp [walFrameSize])]
            rw [hfEnc, List.take_append_of_le_length (by omega), ← hfhLen, List.take_length]
          dsimp only at hg
          rw [htakeFh, walFrameHeader_roundtrip f.header] at hg
          have hsaltFalse : (f.header.salt1 == newHdr.salt1) = false :=
            beq_eq_false_iff_ne.mpr (by rw [hfSalt1]; exact hsaltNe.symm)
          simp [hsaltFalse] at hg
        · simp at hg
    refine ⟨hinitDb, by rw [hpsNew]; exact hpsEq, hpsPos, hdbLen, hencNew, H',
      hprefComm, hprefAck, hviewNew,
      by rw [hcommNew]; simp [FramesInDbBounds],
      fun _ _ => ⟨hdbP, rfl⟩,
      fun _ _ => ⟨hcommEq, hackEq⟩,
      fun _ h => by simp [hnf] at h,
      fun _ h => by simp at h,
      fun _ h => by simp at h,
      fun _ _ _ h => by simp at h,
      fun _ _ _ => ⟨[], encodeWalFrames frames ++ body,
        by simpa [encodeWalFrames, List.append_assoc] using hsyncDur,
        trivial, rfl, hnoForgedBody⟩⟩
  | crash dbCut walCut hcrashWal hcrashCkpt =>
    -- Case split on `s.ckptPhase` and `s.inFlight`
    cases hphase : s.ckptPhase with
    | copyingToDb frames =>
      obtain ⟨hinfNone, hwalP, hcommFs, hfsNe, _, _, hdbBuf⟩ := hph1 frames hphase
      have hwalDur := recover_empty_pending_ckpt s.walDisk hwalP walCut
      have hboundsFs : FramesInDbBounds s.dbDisk.durable.length pageSize frames := by
        rw [hdbLen, ← hcommFs]; exact hcommBounds
      have hdbDur0 : (bufferCheckpointFrames { durable := s.dbDisk.durable, pending := [] } pageSize frames).durable =
          s.dbDisk.durable := bufferCheckpointFrames_durable _ _ _
      have hpendMem := bufferCheckpointFrames_mem_pending { durable := s.dbDisk.durable, pending := [] } pageSize frames
        (by intro op hop; simp at hop)
      have hdbCutMem : ∀ a, a ∈ dbCut.applied →
          ∃ f persisted, f ∈ frames ∧
            a = Sum.inr ⟨(f.header.pageNumber.toNat - 1) * pageSize, f.pageData, persisted⟩ := by
        have hselMem : ∀ op, op ∈ dbCut.selected →
            ∃ f, f ∈ frames ∧ op = Op.write ((f.header.pageNumber.toNat - 1) * pageSize) f.pageData := by
          intro op hop
          have hsub := dbCut.selected_sublist.subset hop
          rw [hdbBuf] at hsub
          exact hpendMem op hsub
        have htornMem := tornList_to_actions_from_frames pageSize frames dbCut.selected dbCut.torn hselMem dbCut.tearing
        intro a ha
        exact htornMem a (dbCut.reordered.symm.subset ha)
      obtain ⟨hlenCrash, hagreeCrash⟩ := crashActions_preserve_outside_pages s.dbDisk.durable pageSize frames
        dbCut.applied hboundsFs hdbCutMem
      have hviewCrash : dualLogicalView pageSize
          ⟨VSqlite.Specs.CrashDisk.recover s.dbDisk dbCut, VSqlite.Specs.CrashDisk.recover s.walDisk walCut⟩ =
          applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
        unfold dualLogicalView at hview ⊢
        rw [hwalDur, recover_matches_committed_prefix, hcommFs]
        rw [recover_matches_committed_prefix, hcommFs] at hview
        rw [← hview]
        exact applyWal_eq_of_agree_outside _ _ frames hagreeCrash
      refine ⟨hinitDb, hpsEq, hpsPos, by simpa [VSqlite.Specs.CrashDisk.recover, hlenCrash] using hdbLen, henc, H',
        hprefComm, hprefAck, hviewCrash,
        by rw [hwalDur]; exact hcommBounds,
        fun _ _ => ⟨rfl, rfl⟩,
        fun h _ => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ _ _ h => by simp at h,
        fun h _ _ => by simp at h⟩
    | afterDbSync frames =>
      obtain ⟨hinfNone, hdbP, hwalP, hcommFs, _, _, _, _⟩ := hph2 frames hphase
      have hdbDur := recover_empty_pending_ckpt s.dbDisk hdbP dbCut
      have hwalDur := recover_empty_pending_ckpt s.walDisk hwalP walCut
      refine ⟨hinitDb, hpsEq, hpsPos, by rw [hdbDur]; exact hdbLen, henc, H',
        hprefComm, hprefAck,
        by simpa [dualLogicalView, hdbDur, hwalDur] using hview,
        by rw [hwalDur]; exact hcommBounds,
        fun _ _ => ⟨rfl, rfl⟩,
        fun h _ => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ _ _ h => by simp at h,
        fun h _ _ => by simp at h⟩
    | writingWalHeader frames newHdr newHdrBytes =>
      obtain ⟨hinfNone, hdbP, hcommFs, _, _, _, _, _, _, hdbViewH'⟩ := hph3 frames newHdr newHdrBytes hphase
      rw [hphase] at hcrashCkpt
      have hdbDur := recover_empty_pending_ckpt s.dbDisk hdbP dbCut
      have hviewCrash : dualLogicalView pageSize
          ⟨VSqlite.Specs.CrashDisk.recover s.dbDisk dbCut, VSqlite.Specs.CrashDisk.recover s.walDisk walCut⟩ =
          applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
        unfold dualLogicalView
        rw [hdbDur, recover_matches_committed_prefix]
        rcases hcrashCkpt with hnil | hsame
        · rw [hnil, hdbViewH']; rfl
        · rw [hsame]
          unfold dualLogicalView at hview
          rw [recover_matches_committed_prefix, hcommFs] at hview
          exact hview
      have hboundsCrash : FramesInDbBounds initDbBytes.length pageSize
          (CommittedPrefix (VSqlite.Specs.CrashDisk.recover s.walDisk walCut).durable) := by
        rcases hcrashCkpt with hnil | hsame
        · rw [hnil]; simp [FramesInDbBounds]
        · rw [hsame, ← hcommFs]; exact hcommBounds
      refine ⟨hinitDb, hpsEq, hpsPos, by rw [hdbDur]; exact hdbLen, henc, H',
        hprefComm, hprefAck, hviewCrash, hboundsCrash,
        fun _ _ => ⟨rfl, rfl⟩,
        fun h _ => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ _ _ h => by simp at h,
        fun h _ _ => by simp at h⟩
    | idle =>
      cases hinf : s.inFlight with
      | none =>
        obtain ⟨hdbP, hwalP⟩ := hnoPend hinf hphase
        have hdbDur := recover_empty_pending_ckpt s.dbDisk hdbP dbCut
        have hwalDur := recover_empty_pending_ckpt s.walDisk hwalP walCut
        refine ⟨hinitDb, hpsEq, hpsPos, by rw [hdbDur]; exact hdbLen, henc, H',
          hprefComm, hprefAck,
          by simpa [dualLogicalView, hdbDur, hwalDur] using hview,
          by rw [hwalDur]; exact hcommBounds,
          fun _ _ => ⟨rfl, rfl⟩,
          fun h _ => by simp at h,
          fun _ h => by simp at h,
          fun _ h => by simp at h,
          fun _ h => by simp at h,
          fun _ _ _ h => by simp at h,
          fun h _ _ => by simp at h⟩
      | some pc =>
        rw [hinf] at hcrashWal
        obtain ⟨existing, _, hdbP, hwalExact, hexValid, hexTrim, hexBounds, hwalBuf,
          hcommEq, hackEq, hpcNe, hpcValid, hpcBounds, hpcTrim, hpcMatch⟩ := hinFlight pc hinf
        have hdbDur := recover_empty_pending_ckpt s.dbDisk hdbP dbCut
        have hcommOld : CommittedPrefix s.walDisk.durable = existing := by
          rw [hwalExact]
          have h := committedPrefix_of_parts s.walHeader s.walHeaderBytes existing []
            henc hexValid hexTrim (noForgedCommitFrame_nil_ckpt _ _)
          simpa using h
        rw [hcommOld] at hcrashWal
        rcases hcrashWal with ⟨postTail, hdurBoth, hnoForgedBoth⟩ | hnoForgedOld
        · -- Case A: in-flight commit frames all survived the crash!
          have hvalidBoth : ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2)
              (existing ++ pc.frames) :=
            (validFrameChain_append _ _ _ _).mpr ⟨hexValid, hpcValid⟩
          have htrimBoth : trimToLastCommit (existing ++ pc.frames) = existing ++ pc.frames :=
            trimToLastCommit_append_of_commit_tail existing pc.frames hpcNe hpcTrim
          have hcommCrash : CommittedPrefix (VSqlite.Specs.CrashDisk.recover s.walDisk walCut).durable =
              existing ++ pc.frames := by
            rw [hdurBoth]
            exact committedPrefix_of_parts s.walHeader s.walHeaderBytes (existing ++ pc.frames) postTail
              henc hvalidBoth htrimBoth hnoForgedBoth
          have hviewCrash : dualLogicalView pageSize
              ⟨VSqlite.Specs.CrashDisk.recover s.dbDisk dbCut, VSqlite.Specs.CrashDisk.recover s.walDisk walCut⟩ =
              applyHistory (dbBytesToLogicalDb initDbBytes pageSize) (H' ++ [pc.writeSet]) := by
            unfold dualLogicalView at hview ⊢
            rw [hdbDur, recover_matches_committed_prefix, hcommCrash, applyWal_append]
            rw [recover_matches_committed_prefix, hcommOld] at hview
            rw [hview, applyHistory_snoc_ckpt, applyWriteSet_eq_applyWal_ckpt _ pc.writeSet pc.frames hpcMatch]
          have hboundsBoth : FramesInDbBounds initDbBytes.length pageSize (existing ++ pc.frames) := by
            intro f hf; simp only [List.mem_append] at hf
            rcases hf with h1 | h2
            · exact hexBounds f h1
            · exact hpcBounds f h2
          refine ⟨hinitDb, hpsEq, hpsPos, by rw [hdbDur]; exact hdbLen, henc, H' ++ [pc.writeSet],
            by rw [hcommEq]; exact isPrefixOf_refl _,
            by rw [hackEq]; exact ⟨[pc.writeSet], rfl⟩,
            hviewCrash,
            by rw [hcommCrash]; exact hboundsBoth,
            fun _ _ => ⟨rfl, rfl⟩,
            fun h _ => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ _ _ h => by simp at h,
            fun h _ _ => by simp at h⟩
        · -- Case B: in-flight commit did NOT produce a forged commit frame; pre-existing prefix preserved!
          have hwritesAfter : ∀ op, op ∈ s.walDisk.pending → WriteAtOrAfter s.walDisk.durable.length op := by
            have hbuf : ∀ op, op ∈ (bufferWalFrames { durable := s.walDisk.durable, pending := [] }
                s.walDisk.durable.length pc.frames).pending → WriteAtOrAfter s.walDisk.durable.length op :=
              bufferWalFrames_writes_after_ckpt { durable := s.walDisk.durable, pending := [] }
                s.walDisk.durable.length s.walDisk.durable.length pc.frames (Nat.le_refl _) (by simp)
            intro op hop
            exact hbuf op (by rw [← hwalBuf]; exact hop)
          have hpres := write_ops_after_durable_preserve_prefix s.walDisk s.walDisk.pending
            hwritesAfter walCut
          have hlenEq : s.walDisk.durable.length =
              s.walHeaderBytes.length + (encodeWalFrames existing).length := by
            rw [hwalExact, List.length_append]
          have hdurDecomp : (VSqlite.Specs.CrashDisk.recover s.walDisk walCut).durable =
              s.walHeaderBytes ++ encodeWalFrames existing ++
                ((VSqlite.Specs.CrashDisk.recover s.walDisk walCut).durable.drop
                  (s.walHeaderBytes.length + (encodeWalFrames existing).length)) := by
            rw [← hlenEq, ← hwalExact]
            exact hpres
          have hcommCrash : CommittedPrefix (VSqlite.Specs.CrashDisk.recover s.walDisk walCut).durable = existing := by
            rw [hdurDecomp]
            exact committedPrefix_of_parts s.walHeader s.walHeaderBytes existing _ henc hexValid hexTrim hnoForgedOld
          have hviewCrash : dualLogicalView pageSize
              ⟨VSqlite.Specs.CrashDisk.recover s.dbDisk dbCut, VSqlite.Specs.CrashDisk.recover s.walDisk walCut⟩ =
              applyHistory (dbBytesToLogicalDb initDbBytes pageSize) H' := by
            unfold dualLogicalView at hview ⊢
            rw [hdbDur, recover_matches_committed_prefix, hcommCrash]
            rw [recover_matches_committed_prefix, hcommOld] at hview
            exact hview
          refine ⟨hinitDb, hpsEq, hpsPos, by rw [hdbDur]; exact hdbLen, henc, H',
            hprefComm, hprefAck, hviewCrash,
            by rw [hcommCrash]; exact hexBounds,
            fun _ _ => ⟨rfl, rfl⟩,
            fun h _ => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ h => by simp at h,
            fun _ _ _ h => by simp at h,
            fun h _ _ => by simp at h⟩
  | recover hdbP hwalP hci henc' hps' hvalid' hprefR1 hprefR2 hviewRec =>
    rename_i recoveredHist hdr' hdrBytes'
    have htrimOld : trimToLastCommit (CommittedPrefix s.walDisk.durable) =
        CommittedPrefix s.walDisk.durable := by
      unfold CommittedPrefix
      cases decodeWalHeader s.walDisk.durable with
      | error _ => rfl
      | ok _ => exact trimToLastCommit_idempotent _
    have hcommNew : CommittedPrefix (hdrBytes' ++ encodeWalFrames (CommittedPrefix s.walDisk.durable)) =
        CommittedPrefix s.walDisk.durable := by
      have h := committedPrefix_of_parts hdr' hdrBytes' (CommittedPrefix s.walDisk.durable) []
        henc' hvalid' htrimOld (noForgedCommitFrame_nil_ckpt _ _)
      simpa using h
    have hviewNew : dualLogicalView pageSize
        ⟨s.dbDisk, { durable := hdrBytes' ++ encodeWalFrames (CommittedPrefix s.walDisk.durable), pending := [] }⟩ =
        applyHistory (dbBytesToLogicalDb initDbBytes pageSize) recoveredHist := by
      rw [hpsEq, hinitDb] at hviewRec
      unfold dualLogicalView at hviewRec ⊢
      rw [recover_matches_committed_prefix, hcommNew]
      rw [recover_matches_committed_prefix] at hviewRec
      exact hviewRec
    refine ⟨hinitDb, by rw [hps']; exact hpsEq, hpsPos, hdbLen, henc', recoveredHist,
      isPrefixOf_refl _, isPrefixOf_refl _, hviewNew,
      by rw [hcommNew]; exact hcommBounds,
      fun _ _ => ⟨hdbP, rfl⟩,
      fun _ _ => ⟨rfl, rfl⟩,
      fun _ h => by simp at h,
      fun _ h => by simp at h,
      fun _ h => by simp at h,
      fun _ _ _ h => by simp at h,
      fun _ _ _ => ⟨CommittedPrefix s.walDisk.durable, [], by simp, hvalid', htrimOld,
        noForgedCommitFrame_nil_ckpt _ _⟩⟩

/--
**Theorem 4 (`crash_refinement_with_checkpoint`):**
Extends `crash_refinement_theorem` from Phase 1.4 to full dual-file execution
traces (`CkptExecTrace`) including arbitrary `CHECKPOINT` operations, mid-commit
crashes, and mid-checkpoint crashes at any phase boundary.

For every reachable state `s` from a clean initial state `s₀`, there exists a
committed history prefix `H'` such that:
1. `IsPrefixOf s.ackedHistory H'` (every acknowledged commit is preserved across
   all checkpoints and crashes),
2. `IsPrefixOf H' s.committedHistory` (no uncommitted or rolled-back write ever appears),
3. `ckptRecoveredLogicalView s = applyHistory (dbBytesToLogicalDb initDbBytes hdr₀.pageSize.toNat) H'`.
-/
theorem crash_refinement_with_checkpoint
    (initDbBytes : List UInt8) (hdr₀ : WalHeader) (hdrBytes₀ : List UInt8) (capacity : Nat)
    (henc₀ : encodeWalHeader hdr₀ = Except.ok hdrBytes₀)
    (hps₀ : 0 < hdr₀.pageSize.toNat)
    {s : CkptSystemState}
    (htrace : CkptExecTrace (initialCkptSystemState initDbBytes hdr₀ hdrBytes₀ capacity) s) :
    ∃ H' : TxHistory,
      IsPrefixOf s.ackedHistory H' ∧
      IsPrefixOf H' s.committedHistory ∧
      ckptRecoveredLogicalView s =
        applyHistory (dbBytesToLogicalDb initDbBytes hdr₀.pageSize.toNat) H' := by
  have hreach : ∀ {a b : CkptSystemState},
      CkptExecTrace a b →
      CkptStateInv initDbBytes hdr₀.pageSize.toNat a →
      CkptStateInv initDbBytes hdr₀.pageSize.toNat b := by
    intro a b htr
    induction htr with
    | refl => exact id
    | step hstep _ ih => exact fun hinv => ih (ckptStateInv_step hinv hstep)
  have hinv := hreach htrace (ckptStateInv_initial initDbBytes hdr₀ hdrBytes₀ capacity henc₀ hps₀)
  rcases hinv with ⟨_, hpsEq, _, _, _, H', hprefComm, hprefAck, hview, _⟩
  refine ⟨H', hprefAck, hprefComm, ?_⟩
  unfold ckptRecoveredLogicalView
  rw [hpsEq]
  exact hview

end VSqlite.Proofs.Checkpoint
