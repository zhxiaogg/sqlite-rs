/-
  Kernel-checked Lean 4 proofs for WAL framing, atomic crash recovery before
  the commit frame, and post-sync durability (`Proofs.WalCommit`).
-/
import Specs.WalLog
import Proofs.CrashDisk
import Proofs.WalCodec

namespace VSqlite.Proofs.WalCommit

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState
open VSqlite.Specs.WalLog
open VSqlite.Proofs.CrashDisk
open VSqlite.Proofs.WalCodec

/-! ### 1. Frame Chain, Encoding, and `trimToLastCommit` Lemmas -/

theorem chainChecksum_append (init : UInt32 × UInt32) (xs ys : List WalFrame) :
    chainChecksum init (xs ++ ys) = chainChecksum (chainChecksum init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons f rest ih => exact ih (f.header.checksum1, f.header.checksum2)

theorem validFrameChain_append (hdr : WalHeader) (init : UInt32 × UInt32)
    (xs ys : List WalFrame) :
    ValidFrameChain hdr init (xs ++ ys) ↔
      ValidFrameChain hdr init xs ∧ ValidFrameChain hdr (chainChecksum init xs) ys := by
  induction xs generalizing init with
  | nil =>
    simp [ValidFrameChain, chainChecksum]
  | cons f rest ih =>
    simp only [List.cons_append, ValidFrameChain, chainChecksum]
    rw [ih (f.header.checksum1, f.header.checksum2)]
    exact and_assoc.symm

theorem encodeWalFrame_length (hdr : WalHeader) (f : WalFrame)
    (hlen : f.pageData.length = hdr.pageSize.toNat) :
    (encodeWalFrame f).length = walFrameSize hdr.pageSize.toNat := by
  simp [encodeWalFrame, encodeWalFrameHeader_length, walFrameSize, hlen]

theorem encodeWalFrames_append (xs ys : List WalFrame) :
    encodeWalFrames (xs ++ ys) = encodeWalFrames xs ++ encodeWalFrames ys := by
  simp [encodeWalFrames, List.flatMap_append]

theorem applyWal_append (db : LogicalDb) (xs ys : List WalFrame) :
    applyWal db (xs ++ ys) = applyWal (applyWal db xs) ys := by
  simp [applyWal, List.foldl_append]

theorem trimToLastCommit_eq_nil_of_no_commit (ys : List WalFrame)
    (hno : ∀ f, f ∈ ys → isCommitFrame f = false) :
    trimToLastCommit ys = [] := by
  induction ys with
  | nil => rfl
  | cons f rest ih =>
    have hrest : trimToLastCommit rest = [] := ih (fun g hg => hno g (by simp [hg]))
    have hf : isCommitFrame f = false := hno f (by simp)
    simp [trimToLastCommit, hrest, hf]

theorem trimToLastCommit_append_of_no_commit (xs ys : List WalFrame)
    (hno : ∀ f, f ∈ ys → isCommitFrame f = false) :
    trimToLastCommit (xs ++ ys) = trimToLastCommit xs := by
  induction xs with
  | nil =>
    simp [trimToLastCommit_eq_nil_of_no_commit ys hno, trimToLastCommit]
  | cons f rest ih =>
    simp only [List.cons_append, trimToLastCommit]
    rw [ih]

theorem trimToLastCommit_append_of_commit_tail (xs ys : List WalFrame)
    (hne : ys ≠ []) (htrim : trimToLastCommit ys = ys) :
    trimToLastCommit (xs ++ ys) = xs ++ ys := by
  induction xs with
  | nil => simpa using htrim
  | cons f rest ih =>
    simp only [List.cons_append, trimToLastCommit]
    rw [ih]
    have hne' : (rest ++ ys).isEmpty = false := by
      cases h : rest ++ ys with
      | nil =>
        have : ys = [] := (List.append_eq_nil_iff.mp h).2
        exact absurd this hne
      | cons _ _ => rfl
    simp [hne']

/-! ### 2. `buildWalFrame` / `buildTxFrames` and `commit_extends_valid_chain` -/

theorem buildWalFrame_valid
    (hdr : WalHeader) (prev : UInt32 × UInt32) (pageNo dbSize : UInt32)
    (pageData : PageBytes) (f : WalFrame)
    (hbuild : buildWalFrame hdr prev pageNo dbSize pageData = Except.ok f)
    (hlen : pageData.length = hdr.pageSize.toNat)
    (hpage : 0 < pageNo.toNat) :
    ValidFrame hdr prev f ∧ f.header.dbSizeAfterCommit = dbSize := by
  unfold buildWalFrame at hbuild
  cases h1 : walChecksum (writeBeU32 pageNo ++ writeBeU32 dbSize) prev hdr.endian with
  | error e => simp [h1] at hbuild
  | ok afterHeader =>
    simp only [h1] at hbuild
    cases h2 : walChecksum pageData afterHeader hdr.endian with
    | error e => simp [h2] at hbuild
    | ok ck =>
      rcases ck with ⟨c1, c2⟩
      simp only [h2, Except.ok.injEq] at hbuild
      subst f
      refine ⟨⟨hlen, hpage, rfl, rfl, ?_⟩, rfl⟩
      simp [verifyWalFrameChecksum, h1, h2]

theorem buildTxFrames_valid
    (hdr : WalHeader) (prev : UInt32 × UInt32) (dbSize : UInt32)
    (txPages : List (UInt32 × PageBytes)) (txFrames : List WalFrame)
    (hbuild : buildTxFrames hdr prev dbSize txPages = Except.ok txFrames)
    (hpages : ∀ entry, entry ∈ txPages → entry.2.length = hdr.pageSize.toNat ∧ 0 < entry.1.toNat) :
    ValidFrameChain hdr prev txFrames ∧
    (txPages ≠ [] → dbSize ≠ 0 → txFrames ≠ [] ∧ trimToLastCommit txFrames = txFrames) := by
  induction txPages generalizing prev txFrames with
  | nil =>
    simp [buildTxFrames] at hbuild
    subst txFrames
    exact ⟨trivial, fun h _ => absurd rfl h⟩
  | cons entry rest ih =>
    rcases entry with ⟨pageNo, pageData⟩
    have hentry := hpages (pageNo, pageData) (by simp)
    cases rest with
    | nil =>
      unfold buildTxFrames at hbuild
      cases hf : buildWalFrame hdr prev pageNo dbSize pageData with
      | error e => simp [hf] at hbuild
      | ok f =>
        simp only [hf, Except.ok.injEq] at hbuild
        subst txFrames
        obtain ⟨hvf, hdb⟩ := buildWalFrame_valid hdr prev pageNo dbSize pageData f hf hentry.1 hentry.2
        refine ⟨⟨hvf, trivial⟩, fun _ hdbnz => ⟨by simp, ?_⟩⟩
        have hcommit : isCommitFrame f = true := by
          simp [isCommitFrame, hdb, hdbnz]
        simp [trimToLastCommit, hcommit]
    | cons next tail =>
      unfold buildTxFrames at hbuild
      cases hf : buildWalFrame hdr prev pageNo 0 pageData with
      | error e => simp [hf] at hbuild
      | ok f =>
        simp only [hf] at hbuild
        cases hrest : buildTxFrames hdr (f.header.checksum1, f.header.checksum2) dbSize (next :: tail) with
        | error e => simp [hrest] at hbuild
        | ok restFrames =>
          simp only [hrest, Except.ok.injEq] at hbuild
          subst txFrames
          obtain ⟨hvf, _⟩ := buildWalFrame_valid hdr prev pageNo 0 pageData f hf hentry.1 hentry.2
          have hrestPages : ∀ e, e ∈ next :: tail → e.2.length = hdr.pageSize.toNat ∧ 0 < e.1.toNat :=
            fun e he => hpages e (by simp [he])
          obtain ⟨hvrest, htrimRest⟩ := ih (f.header.checksum1, f.header.checksum2) restFrames hrest hrestPages
          refine ⟨⟨hvf, hvrest⟩, fun _ hdbnz => ?_⟩
          obtain ⟨hneRest, htrimEq⟩ := htrimRest (by simp) hdbnz
          refine ⟨by simp, ?_⟩
          simp only [trimToLastCommit, htrimEq]
          have hnotEmpty : restFrames.isEmpty = false := by
            cases restFrames with
            | nil => exact absurd rfl hneRest
            | cons _ _ => rfl
          simp [hnotEmpty]

/--
**Theorem 1 (`commit_extends_valid_chain`):**
Appending a transaction's `buildTxFrames` to an existing valid WAL frame chain
yields a valid WAL frame chain, and for any non-empty transaction with `dbSize ≠ 0`,
the extended chain ends with a commit frame (`trimToLastCommit (existing ++ txFrames) = existing ++ txFrames`).
-/
theorem commit_extends_valid_chain
    (hdr : WalHeader)
    (existing : List WalFrame)
    (txPages : List (UInt32 × PageBytes))
    (dbSize : UInt32)
    (txFrames : List WalFrame)
    (hexisting : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing)
    (hbuild : buildTxFrames hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) dbSize txPages = Except.ok txFrames)
    (hpages : ∀ entry, entry ∈ txPages → entry.2.length = hdr.pageSize.toNat ∧ 0 < entry.1.toNat) :
    ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (existing ++ txFrames) ∧
    (txPages ≠ [] → dbSize ≠ 0 →
      trimToLastCommit (existing ++ txFrames) = existing ++ txFrames) := by
  obtain ⟨hvtx, htrimTx⟩ := buildTxFrames_valid hdr
    (chainChecksum (hdr.checksum1, hdr.checksum2) existing) dbSize txPages txFrames hbuild hpages
  refine ⟨(validFrameChain_append hdr (hdr.checksum1, hdr.checksum2) existing txFrames).mpr ⟨hexisting, hvtx⟩, ?_⟩
  intro hne hdbnz
  obtain ⟨hneTx, htrimEq⟩ := htrimTx hne hdbnz
  exact trimToLastCommit_append_of_commit_tail existing txFrames hneTx htrimEq

/-! ### 3. WAL Header & Frame Decoding Lemmas -/

private theorem decodeWalHeader_encodeWalHeader_append
    (hdr : WalHeader) (hdrBytes body : List UInt8)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes) :
    decodeWalHeader (hdrBytes ++ body) = Except.ok hdr := by
  unfold encodeWalHeader at henc
  split at henc
  · contradiction
  · next hfv =>
    have hfv' : hdr.formatVersion = walFormatVersion :=
      bne_eq_false_iff_eq.mp (Bool.of_not_eq_true hfv)
    split at henc
    · contradiction
    · next hps =>
      have hps' : isValidPageSize hdr.pageSize = true := by simpa using hps
      cases hcomp : hdr.computeChecksum with
      | error e => simp [hcomp] at henc
      | ok p =>
        rcases p with ⟨c1, c2⟩
        simp only [hcomp] at henc
        split at henc
        · contradiction
        · next hck =>
          have hck' : hdr.checksum1 = c1 ∧ hdr.checksum2 = c2 := by
            have h := Bool.or_eq_false_iff.mp (Bool.of_not_eq_true hck)
            exact ⟨bne_eq_false_iff_eq.mp h.1, bne_eq_false_iff_eq.mp h.2⟩
          simp only [Except.ok.injEq] at henc
          subst hdrBytes
          cases hdr with
          | mk endian fv ps cseq s1 s2 k1 k2 =>
            simp only [WalHeader.computeChecksum] at hcomp
            simp only at hfv' hps' hck' hcomp
            rcases hck' with ⟨hk1, hk2⟩
            subst hfv' hk1 hk2
            simp [WalHeader.encodePrefix, writeBeU32] at hcomp
            simp [WalHeader.encodePrefix, writeBeU32, decodeWalHeader,
              endian_fromMagic_toMagic, hps', hcomp]

private theorem decodeValidFramesAux_nil
    (hdr : WalHeader) (frameSize : Nat) (hpos : 0 < frameSize) (prev : UInt32 × UInt32) :
    decodeValidFramesAux hdr frameSize hpos prev [] = [] := by
  unfold decodeValidFramesAux
  split
  · rename_i hle
    simp at hle
    omega
  · rfl

theorem decodeValidFramesAux_encodeWalFrames_append
    (hdr : WalHeader) (prev : UInt32 × UInt32)
    (frames : List WalFrame) (tail : List UInt8)
    (hvalid : ValidFrameChain hdr prev frames) :
    let frameSize := walFrameSize hdr.pageSize.toNat
    have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
    decodeValidFramesAux hdr frameSize hpos prev (encodeWalFrames frames ++ tail) =
      frames ++ decodeValidFramesAux hdr frameSize hpos (chainChecksum prev frames) tail := by
  induction frames generalizing prev with
  | nil =>
    simp [encodeWalFrames, chainChecksum]
  | cons f rest ih =>
    rcases hvalid with ⟨⟨hlen, hpage, hs1, hs2, hck⟩, hrest⟩
    dsimp only
    rw [decodeValidFramesAux]
    have hfhLen : (encodeWalFrameHeader f.header).length = walFrameHeaderSize :=
      encodeWalFrameHeader_length f.header
    have hfLen : (encodeWalFrame f).length = walFrameSize hdr.pageSize.toNat :=
      encodeWalFrame_length hdr f hlen
    have hge : walFrameSize hdr.pageSize.toNat ≤
        (encodeWalFrames (f :: rest) ++ tail).length := by
      simp [encodeWalFrames, hfLen]
    simp only [hge, ↓reduceDIte]
    have hsplit : encodeWalFrames (f :: rest) ++ tail =
        encodeWalFrame f ++ (encodeWalFrames rest ++ tail) := by
      simp [encodeWalFrames, List.append_assoc]
    have htakeFrame : (encodeWalFrames (f :: rest) ++ tail).take (walFrameSize hdr.pageSize.toNat) =
        encodeWalFrame f := by
      rw [hsplit, ← hfLen, List.take_left]
    have hdropFrame : (encodeWalFrames (f :: rest) ++ tail).drop (walFrameSize hdr.pageSize.toNat) =
        encodeWalFrames rest ++ tail := by
      rw [hsplit, ← hfLen, List.drop_left]
    have htakeHdr : (encodeWalFrame f).take walFrameHeaderSize = encodeWalFrameHeader f.header := by
      simp [encodeWalFrame, ← hfhLen]
    have hdropHdr : (encodeWalFrame f).drop walFrameHeaderSize = f.pageData := by
      simp [encodeWalFrame, ← hfhLen]
    rw [htakeFrame, htakeHdr, hdropHdr, walFrameHeader_roundtrip f.header]
    simp only [hpage, decide_true, hs1, hs2, hck, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hdropFrame]
    have hih := ih (f.header.checksum1, f.header.checksum2) hrest
    dsimp only at hih
    rw [hih]
    rfl

theorem committedPrefix_of_valid_chain_append
    (hdr : WalHeader) (hdrBytes : List UInt8)
    (existing : List WalFrame) (tail : List UInt8)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hvalid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing) :
    let frameSize := walFrameSize hdr.pageSize.toNat
    have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
    CommittedPrefix (hdrBytes ++ encodeWalFrames existing ++ tail) =
      trimToLastCommit
        (existing ++
          decodeValidFramesAux hdr frameSize hpos
            (chainChecksum (hdr.checksum1, hdr.checksum2) existing) tail) := by
  dsimp only
  unfold CommittedPrefix
  have hhdrLen : hdrBytes.length = walHeaderSize := encodeWalHeader_ok_length hdr hdrBytes henc
  have hassoc : hdrBytes ++ encodeWalFrames existing ++ tail =
      hdrBytes ++ (encodeWalFrames existing ++ tail) := List.append_assoc _ _ _
  rw [hassoc, decodeWalHeader_encodeWalHeader_append hdr hdrBytes _ henc]
  dsimp only
  rw [← hhdrLen, List.drop_left]
  exact congrArg trimToLastCommit
    (decodeValidFramesAux_encodeWalFrames_append hdr (hdr.checksum1, hdr.checksum2) existing tail hvalid)

/-! ### 4. CrashDisk Prefix Preservation for Multi-Write Post-Sync Logs -/

private theorem extend_after_bound' (file : List Byte) (bound offset length : Nat)
    (hbound : bound ≤ file.length) :
    (extend file (offset + length)).take bound = file.take bound := by
  unfold extend
  rw [List.take_append_of_le_length hbound]

private theorem take_applyWrite_outside (file : List Byte) (bound offset : Nat)
    (bytes : List Byte) (hbound : bound ≤ file.length) (houtside : bound ≤ offset) :
    (applyWrite file offset bytes).take bound = file.take bound := by
  cases bytes with
  | nil => rfl
  | cons byte bytes =>
    simp only [applyWrite]
    have hinner :
        bound ≤ (List.take offset (extend file (offset + (byte :: bytes).length))).length := by
      simp
      omega
    rw [List.take_append, List.take_append_of_le_length hinner]
    rw [List.take_take, Nat.min_eq_left houtside]
    rw [extend_after_bound' file bound offset (byte :: bytes).length hbound]
    have hzero : bound -
        (List.take offset (extend file (offset + (byte :: bytes).length)) ++ byte :: bytes).length = 0 := by
      simp
      omega
    rw [hzero]
    simp

/-- A buffered operation is a write starting at or after byte offset `bound`. -/
def WriteAtOrAfter (bound : Nat) : Op → Prop
  | Op.write offset _ => bound ≤ offset
  | Op.truncate _ => False

private theorem applyCrashAction_preserves_prefix_and_len
    (file : List Byte) (bound : Nat) (op : Op) (action : CrashAction)
    (hbound : bound ≤ file.length)
    (hop : WriteAtOrAfter bound op)
    (htear : TearsTo op action) :
    (applyCrashAction file action).take bound = file.take bound ∧
    bound ≤ (applyCrashAction file action).length := by
  cases htear with
  | write offset bytes persisted =>
    simp only [WriteAtOrAfter] at hop
    simp only [applyCrashAction, applyTornWrite]
    refine ⟨take_applyWrite_outside file bound offset _ hbound hop, ?_⟩
    exact Nat.le_trans hbound (length_le_applyWrite _ _ _)
  | truncate size =>
    exact False.elim hop

private theorem foldl_crashActions_preserves_prefix
    (file : List Byte) (bound : Nat) (ops : List Op) (actions : List CrashAction)
    (hbound : bound ≤ file.length)
    (hops : ∀ op, op ∈ ops → WriteAtOrAfter bound op)
    (htorn : TornList ops actions) :
    (actions.foldl applyCrashAction file).take bound = file.take bound := by
  induction htorn generalizing file with
  | nil => rfl
  | cons htear htail ih =>
    rename_i op action ops actions
    simp only [List.foldl_cons]
    obtain ⟨hpre, hlen⟩ :=
      applyCrashAction_preserves_prefix_and_len file bound op action hbound (hops op (by simp)) htear
    rw [ih (applyCrashAction file action) hlen (fun o ho => hops o (by simp [ho])), hpre]

private theorem tornList_perm' {ops : List Op} {actions : List CrashAction}
    (htorn : TornList ops actions) {applied : List CrashAction} (hperm : actions.Perm applied) :
    ∃ ops', ops.Perm ops' ∧ TornList ops' applied := by
  induction hperm generalizing ops with
  | nil =>
    cases htorn with
    | nil => exact ⟨[], .refl _, .nil⟩
  | cons action htail ih =>
    cases htorn with
    | cons htear hrest =>
      obtain ⟨ops', hp, ht⟩ := ih hrest
      exact ⟨_ :: ops', .cons _ hp, .cons htear ht⟩
  | swap x y actions =>
    cases htorn with
    | cons hx hrest =>
      cases hrest with
      | cons hy htail => exact ⟨_, .swap _ _ _, .cons hy (.cons hx htail)⟩
  | trans hleft hright ihleft ihright =>
    obtain ⟨mid, hpmid, htmid⟩ := ihleft htorn
    obtain ⟨last, hplast, htlast⟩ := ihright htmid
    exact ⟨last, hpmid.trans hplast, htlast⟩

theorem write_ops_after_durable_preserve_prefix
    (disk : Disk) (ops : List Op)
    (hwrites : ∀ op, op ∈ ops → WriteAtOrAfter disk.durable.length op)
    (cut : CrashWitness (withPending disk ops)) :
    (recover (withPending disk ops) cut).durable =
      disk.durable ++ (recover (withPending disk ops) cut).durable.drop disk.durable.length := by
  have hselected : ∀ op, op ∈ cut.selected → WriteAtOrAfter disk.durable.length op :=
    fun op hop => hwrites op (cut.selected_sublist.subset hop)
  obtain ⟨reorderedOps, hperm, htorn⟩ := tornList_perm' cut.tearing cut.reordered
  have htake := foldl_crashActions_preserves_prefix disk.durable disk.durable.length
    reorderedOps cut.applied (Nat.le_refl _)
    (fun op hop => hselected op (hperm.symm.subset hop)) htorn
  simp only [List.take_length] at htake
  change (recover (withPending disk ops) cut).durable.take disk.durable.length = disk.durable at htake
  have hrecon := List.take_append_drop disk.durable.length (recover (withPending disk ops) cut).durable
  rw [htake] at hrecon
  exact hrecon.symm

/-! ### 5. Theorem 2: `crash_before_commit_frame_atomic` -/

/--
**Theorem 2 (`crash_before_commit_frame_atomic`):**
Suppose a WAL disk has a synced durable image consisting of a valid header `hdr`
and a valid committed chain `existing`. Any sequence of uncommitted writes
buffered at offsets `≥ disk.durable.length` (i.e. before the commit frame is
synced) is crash-atomic: for EVERY crash cut `cut`, under the explicit
collision-freedom hypothesis `NoForgedCommitFrame` on the post-crash tail bytes,
`CommittedPrefix` recovers `existing` identically and `applyWal` yields the
exact pre-transaction logical database state.
-/
theorem crash_before_commit_frame_atomic
    (hdr : WalHeader) (hdrBytes : List UInt8)
    (existing : List WalFrame)
    (disk : Disk) (ops : List Op)
    (hdurable : disk.durable = hdrBytes ++ encodeWalFrames existing)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hvalid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing)
    (htrim : trimToLastCommit existing = existing)
    (hwrites : ∀ op, op ∈ ops → WriteAtOrAfter disk.durable.length op)
    (cut : CrashWitness (withPending disk ops))
    (hNoForged : NoForgedCommitFrame hdr
      (chainChecksum (hdr.checksum1, hdr.checksum2) existing)
      ((recover (withPending disk ops) cut).durable.drop disk.durable.length)) :
    CommittedPrefix (recover (withPending disk ops) cut).durable = existing ∧
    ∀ baseDb : LogicalDb,
      applyWal baseDb (CommittedPrefix (recover (withPending disk ops) cut).durable) =
        applyWal baseDb existing := by
  have hsplit := write_ops_after_durable_preserve_prefix disk ops hwrites cut
  let tail := (recover (withPending disk ops) cut).durable.drop disk.durable.length
  have hpost : (recover (withPending disk ops) cut).durable =
      hdrBytes ++ encodeWalFrames existing ++ tail := by
    rw [← hdurable]
    exact hsplit
  have hcomm : CommittedPrefix (recover (withPending disk ops) cut).durable = existing := by
    rw [hpost]
    rw [committedPrefix_of_valid_chain_append hdr hdrBytes existing tail henc hvalid]
    rw [trimToLastCommit_append_of_no_commit existing _ hNoForged]
    exact htrim
  exact ⟨hcomm, fun baseDb => by rw [hcomm]⟩

/-! ### 6. Theorem 3: `commit_durable_after_sync` -/

private theorem applyWrite_at_end (file bytes : List Byte) :
    applyWrite file file.length bytes = file ++ bytes := by
  cases bytes with
  | nil => simp [applyWrite]
  | cons b bs =>
    simp only [applyWrite, extend]
    have hsub : file.length + (b :: bs).length - file.length = (b :: bs).length := by omega
    rw [hsub]
    have htake : (file ++ List.replicate (b :: bs).length 0).take file.length = file :=
      List.take_left
    have hdrop : (file ++ List.replicate (b :: bs).length 0).drop (file.length + (b :: bs).length) = [] := by
      apply List.drop_eq_nil_of_le
      simp
    rw [htake, hdrop, List.append_nil]

private def frameOps (offset : Nat) : List WalFrame → List Op
  | [] => []
  | f :: rest =>
    Op.write offset (encodeWalFrameHeader f.header) ::
    Op.write (offset + walFrameHeaderSize) f.pageData ::
    frameOps (offset + (encodeWalFrame f).length) rest

private theorem bufferWalFrames_pending (disk : Disk) (offset : Nat) (frames : List WalFrame) :
    (bufferWalFrames disk offset frames).pending = disk.pending ++ frameOps offset frames := by
  induction frames generalizing disk offset with
  | nil => simp [bufferWalFrames, frameOps]
  | cons f rest ih =>
    simp only [bufferWalFrames, bufferWalFrame, stepWrite, frameOps]
    rw [ih]
    simp [List.append_assoc]

private theorem foldl_frameOps_at_end (durable : List Byte) (frames : List WalFrame) :
    (frameOps durable.length frames).foldl applyOp durable = durable ++ encodeWalFrames frames := by
  induction frames generalizing durable with
  | nil => simp [frameOps, encodeWalFrames]
  | cons f rest ih =>
    simp only [frameOps, List.foldl_cons, applyOp]
    rw [applyWrite_at_end]
    have hlen1 : (durable ++ encodeWalFrameHeader f.header).length =
        durable.length + walFrameHeaderSize := by
      simp [encodeWalFrameHeader_length]
    rw [← hlen1, applyWrite_at_end]
    have hlen2 : durable.length + (encodeWalFrame f).length =
        (durable ++ encodeWalFrameHeader f.header ++ f.pageData).length := by
      simp [encodeWalFrame, List.length_append]
    rw [hlen2, ih]
    simp [encodeWalFrames, encodeWalFrame, List.append_assoc]

private theorem foldl_bufferWalFrames_at_end (durable : List Byte) (frames : List WalFrame) :
    (bufferWalFrames { durable := durable, pending := [] } durable.length frames).pending.foldl
      applyOp durable = durable ++ encodeWalFrames frames := by
  rw [bufferWalFrames_pending]
  simp only [List.nil_append]
  exact foldl_frameOps_at_end durable frames

/--
**Theorem 3 (`commit_durable_after_sync`):**
Once a transaction's valid frames `txFrames` (ending with a commit frame) are
appended to a synced WAL disk via `bufferWalFrames` and persisted via `stepSync`,
EVERY subsequent crash cut `cut` recovers `existing ++ txFrames` as the
`CommittedPrefix` and replays `applyWal (applyWal baseDb existing) txFrames`.
-/
theorem commit_durable_after_sync
    (hdr : WalHeader) (hdrBytes : List UInt8)
    (existing txFrames : List WalFrame)
    (disk : Disk)
    (hpending : disk.pending = [])
    (hdurable : disk.durable = hdrBytes ++ encodeWalFrames existing)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hexisting : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing)
    (htxValid : ValidFrameChain hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) txFrames)
    (hne : txFrames ≠ [])
    (htrimTx : trimToLastCommit txFrames = txFrames)
    (cut : CrashWitness (stepSync (bufferWalFrames disk disk.durable.length txFrames))) :
    let synced := stepSync (bufferWalFrames disk disk.durable.length txFrames)
    (recover synced cut).durable = hdrBytes ++ encodeWalFrames (existing ++ txFrames) ∧
    CommittedPrefix (recover synced cut).durable = existing ++ txFrames ∧
    ∀ baseDb : LogicalDb,
      applyWal baseDb (CommittedPrefix (recover synced cut).durable) =
        applyWal (applyWal baseDb existing) txFrames := by
  dsimp only
  have hbar := sync_establishes_barrier (bufferWalFrames disk disk.durable.length txFrames) cut
  have hdur : (recover (stepSync (bufferWalFrames disk disk.durable.length txFrames)) cut).durable =
      hdrBytes ++ encodeWalFrames (existing ++ txFrames) := by
    rw [hbar]
    simp only [stepSync]
    have hdiskEq : disk = { durable := disk.durable, pending := [] } := by
      cases disk
      simp only at hpending
      subst hpending
      rfl
    have hfold := foldl_bufferWalFrames_at_end disk.durable txFrames
    have hbufEq : (bufferWalFrames disk disk.durable.length txFrames).pending =
        (bufferWalFrames { durable := disk.durable, pending := [] } disk.durable.length txFrames).pending := by
      rw [← hdiskEq]
    have hdurEq : (bufferWalFrames disk disk.durable.length txFrames).durable = disk.durable := by
      have : ∀ (d : Disk) (off : Nat) (fs : List WalFrame),
          (bufferWalFrames d off fs).durable = d.durable := by
        intro d off fs
        induction fs generalizing d off with
        | nil => rfl
        | cons g gs ihg => exact ihg _ _
      exact this disk disk.durable.length txFrames
    rw [hdurEq, hbufEq, hfold, hdurable, List.append_assoc, encodeWalFrames_append]
  have hchain : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (existing ++ txFrames) :=
    (validFrameChain_append hdr (hdr.checksum1, hdr.checksum2) existing txFrames).mpr ⟨hexisting, htxValid⟩
  have hcomm : CommittedPrefix (recover (stepSync (bufferWalFrames disk disk.durable.length txFrames)) cut).durable =
      existing ++ txFrames := by
    rw [hdur]
    have hnil := committedPrefix_of_valid_chain_append hdr hdrBytes (existing ++ txFrames) [] henc hchain
    simp only [List.append_nil] at hnil
    rw [hnil, decodeValidFramesAux_nil, List.append_nil]
    exact trimToLastCommit_append_of_commit_tail existing txFrames hne htrimTx
  refine ⟨hdur, hcomm, fun baseDb => ?_⟩
  rw [hcomm, applyWal_append]

end VSqlite.Proofs.WalCommit
