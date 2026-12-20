/-
  Kernel-checked Lean 4 proofs for WAL Crash Recovery (`RECOVER`) and the
  Multi-Transaction Crash Refinement Theorem (`Proofs.WalRecovery`).

  Proves with 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, kernel-only axioms:
  1. `recover_total_panic_free`
  2. `recover_matches_committed_prefix`
  3. `recover_idempotent` (plus `recover_step_idempotent`)
  4. `crash_refinement_theorem` (headline Phase 1 theorem)
-/
import Specs.CrashRefinement
import Proofs.CrashDisk
import Proofs.WalCodec
import Proofs.WalCommit

namespace VSqlite.Proofs.WalRecovery

open VSqlite.Specs (Error)
open VSqlite.Specs.CrashDisk
open VSqlite.Specs.WalCodec
open VSqlite.Specs.PagerState
open VSqlite.Specs.WalLog
open VSqlite.Specs.CrashRefinement
open VSqlite.Proofs.CrashDisk
open VSqlite.Proofs.WalCodec
open VSqlite.Proofs.WalCommit

/-! ### 1. Prefix, `trimToLastCommit`, and `decodeValidFramesAux` Lemmas -/

theorem isPrefixOf_refl {α : Type} (xs : List α) : IsPrefixOf xs xs :=
  ⟨[], List.append_nil xs⟩

theorem isPrefixOf_trans {α : Type} {xs ys zs : List α}
    (h1 : IsPrefixOf xs ys) (h2 : IsPrefixOf ys zs) : IsPrefixOf xs zs := by
  rcases h1 with ⟨r1, hr1⟩
  rcases h2 with ⟨r2, hr2⟩
  exact ⟨r1 ++ r2, by rw [← List.append_assoc, hr1, hr2]⟩

theorem trimToLastCommit_isPrefix (frames : List WalFrame) :
    IsPrefixOf (trimToLastCommit frames) frames := by
  induction frames with
  | nil => exact ⟨[], rfl⟩
  | cons f rest ih =>
    rcases ih with ⟨r, hr⟩
    simp only [trimToLastCommit]
    cases htail : trimToLastCommit rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases isCommitFrame f with
      | true => exact ⟨rest, rfl⟩
      | false => exact ⟨f :: rest, rfl⟩
    | cons g gs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [htail] at hr
      exact ⟨r, by simp [← hr]⟩

theorem trimToLastCommit_idempotent (frames : List WalFrame) :
    trimToLastCommit (trimToLastCommit frames) = trimToLastCommit frames := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
    simp only [trimToLastCommit]
    cases htail : trimToLastCommit rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases hc : isCommitFrame f with
      | true => simp [trimToLastCommit, hc]
      | false => rfl
    | cons g gs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [htail] at ih
      change (if (trimToLastCommit (g :: gs)).isEmpty then if isCommitFrame f then [f] else []
              else f :: trimToLastCommit (g :: gs)) = f :: g :: gs
      rw [ih]
      rfl

theorem decodeValidFramesAux_valid
    (hdr : WalHeader) (prev : UInt32 × UInt32) (bytes : List UInt8) :
    let frameSize := walFrameSize hdr.pageSize.toNat
    have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
    ValidFrameChain hdr prev (decodeValidFramesAux hdr frameSize hpos prev bytes) := by
  dsimp only
  generalize hn : bytes.length = n
  induction n using Nat.strongRecOn generalizing bytes prev with
  | ind n ih =>
    rw [decodeValidFramesAux]
    split
    · rename_i hlen
      cases hdec : decodeWalFrameHeader ((bytes.take (walFrameSize hdr.pageSize.toNat)).take walFrameHeaderSize) with
      | error _ => simp [hdec, ValidFrameChain]
      | ok fh =>
        simp only [hdec]
        cases hv : verifyWalFrameChecksum fh
            ((bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize)
            prev hdr.endian with
        | error _ => simp [ValidFrameChain]
        | ok b =>
          cases b with
          | false => simp [ValidFrameChain]
          | true =>
            simp only [Bool.and_true]
            split
            · rename_i hcond
              have hcond' : 0 < fh.pageNumber.toNat ∧ fh.salt1 = hdr.salt1 ∧ fh.salt2 = hdr.salt2 := by
                simpa [Bool.and_eq_true, and_assoc] using hcond
              rcases hcond' with ⟨hpage, hs1, hs2⟩
              have hpageLen : ((bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize).length =
                  hdr.pageSize.toNat := by
                rw [List.length_drop, List.length_take, Nat.min_eq_left hlen]
                simp [walFrameSize]
              have hlt : (bytes.drop (walFrameSize hdr.pageSize.toNat)).length < n := by
                rw [← hn, List.length_drop]
                simp only [walFrameSize, walFrameHeaderSize] at hlen ⊢
                omega
              refine ⟨⟨hpageLen, hpage, hs1, hs2, hv⟩, ?_⟩
              exact ih (bytes.drop (walFrameSize hdr.pageSize.toNat)).length hlt
                (fh.checksum1, fh.checksum2) (bytes.drop (walFrameSize hdr.pageSize.toNat)) rfl
            · simp [ValidFrameChain]
    · simp [ValidFrameChain]

theorem decodeValidFramesAux_payload
    (hdr : WalHeader) (prev : UInt32 × UInt32) (bytes : List UInt8) (k : Nat) :
    let frameSize := walFrameSize hdr.pageSize.toNat
    have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
    ∀ hk : k < (decodeValidFramesAux hdr frameSize hpos prev bytes).length,
      k * frameSize + walFrameHeaderSize + hdr.pageSize.toNat ≤ bytes.length ∧
      (bytes.drop (k * frameSize + walFrameHeaderSize)).take hdr.pageSize.toNat =
        ((decodeValidFramesAux hdr frameSize hpos prev bytes)[k]'hk).pageData := by
  dsimp only
  have hpos : 0 < walFrameSize hdr.pageSize.toNat := by
    simp only [walFrameSize, walFrameHeaderSize]; omega
  induction k generalizing bytes prev with
  | zero =>
    intro hk
    have hstep := hk
    rw [decodeValidFramesAux] at hstep
    split at hstep
    · rename_i hlen
      cases hdec : decodeWalFrameHeader ((bytes.take (walFrameSize hdr.pageSize.toNat)).take walFrameHeaderSize) with
      | error _ => simp [hdec] at hstep
      | ok fh =>
        simp only [hdec] at hstep
        cases hv : verifyWalFrameChecksum fh
            ((bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize)
            prev hdr.endian with
        | error _ => simp [hv] at hstep
        | ok b =>
          cases b with
          | false => simp [hv] at hstep
          | true =>
            simp only [hv, Bool.and_true] at hstep
            split at hstep
            · rename_i hcond
              have hle : 0 * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize + hdr.pageSize.toNat ≤ bytes.length := by
                simp only [Nat.zero_mul, Nat.zero_add]
                simpa [walFrameSize] using hlen
              refine ⟨hle, ?_⟩
              have hdef : decodeValidFramesAux hdr (walFrameSize hdr.pageSize.toNat) hpos prev bytes =
                  ⟨fh, (bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize⟩ ::
                    decodeValidFramesAux hdr (walFrameSize hdr.pageSize.toNat) hpos
                      (fh.checksum1, fh.checksum2) (bytes.drop (walFrameSize hdr.pageSize.toNat)) := by
                rw [decodeValidFramesAux]
                simp only [hlen, ↓reduceDIte, hdec, hv, Bool.and_true, hcond, ↓reduceIte]
              simp only [hdef, List.getElem_cons_zero]
              simp only [Nat.zero_mul, Nat.zero_add, walFrameSize, List.drop_take]
              congr 1
              omega
            · simp at hstep
    · simp at hstep
  | succ k ih =>
    intro hk
    have hstep := hk
    rw [decodeValidFramesAux] at hstep
    split at hstep
    · rename_i hlen
      cases hdec : decodeWalFrameHeader ((bytes.take (walFrameSize hdr.pageSize.toNat)).take walFrameHeaderSize) with
      | error _ => simp [hdec] at hstep
      | ok fh =>
        simp only [hdec] at hstep
        cases hv : verifyWalFrameChecksum fh
            ((bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize)
            prev hdr.endian with
        | error _ => simp [hv] at hstep
        | ok b =>
          cases b with
          | false => simp [hv] at hstep
          | true =>
            simp only [hv, Bool.and_true] at hstep
            split at hstep
            · rename_i hcond
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hstep
              obtain ⟨hleRest, hpayRest⟩ := ih (fh.checksum1, fh.checksum2)
                (bytes.drop (walFrameSize hdr.pageSize.toNat)) hstep
              have hle : (k + 1) * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize + hdr.pageSize.toNat ≤ bytes.length := by
                rw [List.length_drop] at hleRest
                have : (k + 1) * walFrameSize hdr.pageSize.toNat = walFrameSize hdr.pageSize.toNat + k * walFrameSize hdr.pageSize.toNat := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                omega
              refine ⟨hle, ?_⟩
              have hdef : decodeValidFramesAux hdr (walFrameSize hdr.pageSize.toNat) hpos prev bytes =
                  ⟨fh, (bytes.take (walFrameSize hdr.pageSize.toNat)).drop walFrameHeaderSize⟩ ::
                    decodeValidFramesAux hdr (walFrameSize hdr.pageSize.toNat) hpos
                      (fh.checksum1, fh.checksum2) (bytes.drop (walFrameSize hdr.pageSize.toNat)) := by
                rw [decodeValidFramesAux]
                simp only [hlen, ↓reduceDIte, hdec, hv, Bool.and_true, hcond, ↓reduceIte]
              simp only [hdef, List.getElem_cons_succ]
              rw [← hpayRest, List.drop_drop]
              have hadd : walFrameSize hdr.pageSize.toNat + (k * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize) =
                  (k + 1) * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize := by
                rw [Nat.add_mul, Nat.one_mul]
                omega
              rw [hadd]
            · simp at hstep
    · simp at hstep

theorem decodeWalHeader_length_ge (walBytes : List UInt8) (hdr : WalHeader)
    (hdec : decodeWalHeader walBytes = Except.ok hdr) :
    walHeaderSize ≤ walBytes.length := by
  unfold decodeWalHeader at hdec
  split at hdec
  · simp [walHeaderSize]
  · simp at hdec

theorem committedPrefix_readWalFramePayload
    (walBytes : List UInt8) (hdr : WalHeader)
    (hdec : decodeWalHeader walBytes = Except.ok hdr)
    (k : Nat) (hk : k < (CommittedPrefix walBytes).length) :
    readWalFramePayload walBytes hdr.pageSize.toNat (k + 1) =
      some (((CommittedPrefix walBytes)[k]'hk).pageData) := by
  have hhdrLe : walHeaderSize ≤ walBytes.length := decodeWalHeader_length_ge walBytes hdr hdec
  let frameSize := walFrameSize hdr.pageSize.toNat
  have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
  let allFrames := decodeValidFramesAux hdr frameSize hpos (hdr.checksum1, hdr.checksum2)
    (walBytes.drop walHeaderSize)
  have hcommEq : CommittedPrefix walBytes = trimToLastCommit allFrames := by
    unfold CommittedPrefix
    simp [hdec, allFrames, frameSize]
  obtain ⟨rest, hpref⟩ := trimToLastCommit_isPrefix allFrames
  have hkAll : k < allFrames.length := by
    rw [← hpref, List.length_append, ← hcommEq]
    omega
  have hframeEq : (CommittedPrefix walBytes)[k]'hk = allFrames[k]'hkAll := by
    have hk' : k < (trimToLastCommit allFrames).length := by simpa [hcommEq] using hk
    have hget : (trimToLastCommit allFrames ++ rest)[k]'(by rw [hpref]; exact hkAll) =
        (trimToLastCommit allFrames)[k]'hk' := List.getElem_append_left hk'
    simpa [hcommEq, hpref] using hget.symm
  obtain ⟨hleDrop, hpayDrop⟩ := decodeValidFramesAux_payload hdr (hdr.checksum1, hdr.checksum2)
    (walBytes.drop walHeaderSize) k hkAll
  rw [List.length_drop] at hleDrop
  rw [List.drop_drop] at hpayDrop
  unfold readWalFramePayload
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hle : walHeaderSize + k * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize + hdr.pageSize.toNat ≤ walBytes.length := by
    omega
  simp only [hle, ↓reduceIte]
  rw [hframeEq, ← hpayDrop]
  have hadd : walHeaderSize + (k * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize) =
      walHeaderSize + k * walFrameSize hdr.pageSize.toNat + walFrameHeaderSize := by
    omega
  rw [hadd]

/-! ### 2. `WalIndex` Lemmas & Theorem 2 (`recover_matches_committed_prefix`) -/

theorem walIndexLookup_record_same (idx : WalIndex) (p : Nat) (f : FrameNo) (page : PageNo)
    (heq : p = page.1) :
    walIndexLookup (walIndexRecord idx p f) page = some f := by
  induction idx with
  | nil => simp [walIndexRecord, walIndexLookup, heq]
  | cons entry rest ih =>
    rcases entry with ⟨q, g⟩
    simp only [walIndexRecord]
    by_cases hqp : q == p
    · have hqp' : q = p := beq_iff_eq.mp hqp
      simp [walIndexLookup, hqp', heq]
    · have hqne : (q == page.1) = false := by
        rw [← heq]
        exact Bool.eq_false_iff.mpr hqp
      simp [hqp, walIndexLookup, hqne, ih]

theorem walIndexLookup_record_other (idx : WalIndex) (p : Nat) (f : FrameNo) (page : PageNo)
    (hne : p ≠ page.1) :
    walIndexLookup (walIndexRecord idx p f) page = walIndexLookup idx page := by
  induction idx with
  | nil =>
    have hpne : (p == page.1) = false := beq_eq_false_iff_ne.mpr hne
    simp [walIndexRecord, walIndexLookup, hpne]
  | cons entry rest ih =>
    rcases entry with ⟨q, g⟩
    simp only [walIndexRecord]
    by_cases hqp : q == p
    · have hqp' : q = p := beq_iff_eq.mp hqp
      have hqne : (q == page.1) = false := beq_eq_false_iff_ne.mpr (by rw [hqp']; exact hne)
      simp [hqp, walIndexLookup, hqne]
    · simp only [hqp, Bool.false_eq_true, ↓reduceIte, walIndexLookup]
      by_cases hqpage : q == page.1
      · simp [hqpage]
      · simp [hqpage, ih]

theorem walIndexRecord_mem (idx : WalIndex) (p : Nat) (f : FrameNo) (entry : Nat × FrameNo)
    (hmem : entry ∈ walIndexRecord idx p f) :
    entry = (p, f) ∨ entry ∈ idx := by
  induction idx with
  | nil =>
    simp [walIndexRecord] at hmem
    exact Or.inl hmem
  | cons head rest ih =>
    rcases head with ⟨q, g⟩
    simp only [walIndexRecord] at hmem
    split at hmem
    · rename_i hqp
      have hqp' : q = p := beq_iff_eq.mp hqp
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact Or.inl (by simp [hqp'])
      · exact Or.inr (by simp [hrest])
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact Or.inr (by simp)
      · rcases ih hrest with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (by simp [hr])

theorem buildWalIndexAux_bounds
    (hdr : WalHeader) (prev : UInt32 × UInt32) (idx : WalIndex) (baseFrame : Nat)
    (frames : List WalFrame)
    (hvalid : ValidFrameChain hdr prev frames)
    (hbase : 1 ≤ baseFrame)
    (hidx : ∀ e, e ∈ idx → 0 < e.1 ∧ 1 ≤ e.2 ∧ e.2 < baseFrame) :
    ∀ e, e ∈ buildWalIndexAux idx baseFrame frames →
      0 < e.1 ∧ 1 ≤ e.2 ∧ e.2 < baseFrame + frames.length := by
  induction frames generalizing idx baseFrame prev with
  | nil =>
    intro e he
    simpa [buildWalIndexAux] using hidx e he
  | cons f rest ih =>
    rcases hvalid with ⟨⟨_, hpage, _, _, _⟩, hrest⟩
    intro e he
    simp only [buildWalIndexAux] at he
    have hidx' : ∀ x, x ∈ walIndexRecord idx f.header.pageNumber.toNat baseFrame →
        0 < x.1 ∧ 1 ≤ x.2 ∧ x.2 < baseFrame + 1 := by
      intro x hx
      rcases walIndexRecord_mem idx f.header.pageNumber.toNat baseFrame x hx with rfl | hprev
      · exact ⟨hpage, hbase, Nat.lt_succ_self baseFrame⟩
      · obtain ⟨hp, h1, h2⟩ := hidx x hprev
        exact ⟨hp, h1, Nat.lt_trans h2 (Nat.lt_succ_self baseFrame)⟩
    have hres := ih (f.header.checksum1, f.header.checksum2)
      (walIndexRecord idx f.header.pageNumber.toNat baseFrame) (baseFrame + 1)
      hrest (Nat.le_trans hbase (Nat.le_succ baseFrame)) hidx' e he
    obtain ⟨hp, h1, h2⟩ := hres
    refine ⟨hp, h1, ?_⟩
    simp only [List.length_cons]
    have hrew : baseFrame + 1 + rest.length = baseFrame + (rest.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [← hrew]
    exact h2

private def indexView (baseDb : LogicalDb) (walBytes : List UInt8) (pageSize : Nat)
    (idx : WalIndex) : LogicalDb :=
  fun page =>
    match walIndexLookup idx page with
    | none => baseDb page
    | some frameNo =>
      match readWalFramePayload walBytes pageSize frameNo with
      | some pageBytes => some pageBytes
      | none => baseDb page

private theorem buildWalIndexAux_indexView
    (baseDb accDb : LogicalDb) (walBytes : List UInt8) (pageSize : Nat)
    (idx : WalIndex) (baseFrame : Nat) (frames : List WalFrame)
    (hinv : indexView baseDb walBytes pageSize idx = accDb)
    (hpay : ∀ j : Nat, ∀ hj : j < frames.length,
      readWalFramePayload walBytes pageSize (baseFrame + j) = some ((frames[j]'hj).pageData)) :
    indexView baseDb walBytes pageSize (buildWalIndexAux idx baseFrame frames) =
      applyWal accDb frames := by
  induction frames generalizing idx baseFrame accDb with
  | nil =>
    simpa [buildWalIndexAux, applyWal] using hinv
  | cons f rest ih =>
    simp only [buildWalIndexAux, applyWal, List.foldl_cons]
    have hinv' : indexView baseDb walBytes pageSize
        (walIndexRecord idx f.header.pageNumber.toNat baseFrame) = applyWalFrame accDb f := by
      funext page
      unfold indexView applyWalFrame
      by_cases heq : f.header.pageNumber.toNat = page.1
      · rw [walIndexLookup_record_same idx f.header.pageNumber.toNat baseFrame page heq]
        have hfPay := hpay 0 (by simp)
        simp only [Nat.add_zero] at hfPay
        simp [heq, hfPay]
      · rw [walIndexLookup_record_other idx f.header.pageNumber.toNat baseFrame page heq]
        have hneB : (f.header.pageNumber.toNat == page.1) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        have := congrFun hinv page
        simpa [indexView] using this
    have hpay' : ∀ j : Nat, ∀ hj : j < rest.length,
        readWalFramePayload walBytes pageSize (baseFrame + 1 + j) = some ((rest[j]'hj).pageData) := by
      intro j hj
      have h := hpay (j + 1) (by simp [hj])
      have hadd : baseFrame + (j + 1) = baseFrame + 1 + j := by
        rw [Nat.add_assoc, Nat.add_comm j 1, ← Nat.add_assoc]
      rw [← hadd]
      exact h
    exact ih (applyWalFrame accDb f) (walIndexRecord idx f.header.pageNumber.toNat baseFrame)
      (baseFrame + 1) hinv' hpay'

/--
**Theorem 2 (`recover_matches_committed_prefix`):**
For any base database `db` and arbitrary `.db-wal` byte image `wal`, the WAL-first
logical view over `recoverWal wal` is byte-for-byte identical to replaying
`CommittedPrefix wal` onto `db`.
-/
theorem recover_matches_committed_prefix (db : LogicalDb) (wal : List UInt8) :
    logicalView db (recoverWal wal) = applyWal db (CommittedPrefix wal) := by
  unfold recoverWal
  cases hdec : decodeWalHeader wal with
  | error e =>
    funext page
    simp [logicalView, CommittedPrefix, hdec, applyWal]
  | ok hdr =>
    have hpay : ∀ j : Nat, ∀ hj : j < (CommittedPrefix wal).length,
        readWalFramePayload wal hdr.pageSize.toNat (1 + j) =
          some (((CommittedPrefix wal)[j]'hj).pageData) := by
      intro j hj
      have h := committedPrefix_readWalFramePayload wal hdr hdec j hj
      simpa [Nat.add_comm] using h
    have hinv0 : indexView db wal hdr.pageSize.toNat [] = db := by
      funext page
      simp [indexView, walIndexLookup]
    have hmain := buildWalIndexAux_indexView db db wal hdr.pageSize.toNat [] 1
      (CommittedPrefix wal) hinv0 hpay
    exact hmain

/-! ### 3. Theorem 1 (`recover_total_panic_free`) -/

/--
**Theorem 1 (`recover_total_panic_free`):**
Substantive, non-vacuous classification of `recoverWal` on every arbitrary byte
sequence `wal : List UInt8`:
- Either `wal` does not start with a valid 32-byte WAL header, in which case
  `recoverWal wal` returns an empty index (`header = none`, `index = []`,
  `mxFrame = 0`) and `logicalView db (recoverWal wal) = db` for every `db`;
- Or `wal` has a valid WAL header `hdr`, in which case `recoverWal wal` yields
  `header = some hdr`, `mxFrame = (CommittedPrefix wal).length`, a valid
  commit-terminated frame chain `CommittedPrefix wal`, every index entry `(p, f)`
  in bounds `0 < p ∧ 1 ≤ f ≤ mxFrame`, and `logicalView db (recoverWal wal) = applyWal db (CommittedPrefix wal)`.
-/
theorem recover_total_panic_free (wal : List UInt8) :
    ((∃ e, decodeWalHeader wal = Except.error e) ∧
      (recoverWal wal).header = none ∧
      (recoverWal wal).index = [] ∧
      (recoverWal wal).mxFrame = 0 ∧
      ∀ db : LogicalDb, logicalView db (recoverWal wal) = db) ∨
    (∃ hdr : WalHeader,
      decodeWalHeader wal = Except.ok hdr ∧
      (recoverWal wal).header = some hdr ∧
      (recoverWal wal).mxFrame = (CommittedPrefix wal).length ∧
      ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (CommittedPrefix wal) ∧
      trimToLastCommit (CommittedPrefix wal) = CommittedPrefix wal ∧
      (∀ entry, entry ∈ (recoverWal wal).index →
        0 < entry.1 ∧ 1 ≤ entry.2 ∧ entry.2 ≤ (recoverWal wal).mxFrame) ∧
      ∀ db : LogicalDb, logicalView db (recoverWal wal) = applyWal db (CommittedPrefix wal)) := by
  cases hdec : decodeWalHeader wal with
  | error e =>
    left
    refine ⟨⟨e, rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp [recoverWal, hdec]
    · simp [recoverWal, hdec]
    · simp [recoverWal, hdec]
    · intro db
      funext page
      simp [recoverWal, hdec, logicalView]
  | ok hdr =>
    right
    refine ⟨hdr, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [recoverWal, hdec]
    · simp [recoverWal, hdec]
    · let frameSize := walFrameSize hdr.pageSize.toNat
      have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
      let allFrames := decodeValidFramesAux hdr frameSize hpos (hdr.checksum1, hdr.checksum2)
        (wal.drop walHeaderSize)
      have hallValid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) allFrames :=
        decodeValidFramesAux_valid hdr (hdr.checksum1, hdr.checksum2) (wal.drop walHeaderSize)
      have hcommEq : CommittedPrefix wal = trimToLastCommit allFrames := by
        unfold CommittedPrefix
        simp [hdec, allFrames, frameSize]
      obtain ⟨rest, hpref⟩ := trimToLastCommit_isPrefix allFrames
      rw [← hpref] at hallValid
      rw [hcommEq]
      exact ((validFrameChain_append hdr (hdr.checksum1, hdr.checksum2)
        (trimToLastCommit allFrames) rest).mp hallValid).1
    · unfold CommittedPrefix
      simp only [hdec]
      exact trimToLastCommit_idempotent _
    · intro entry hentry
      simp only [recoverWal, hdec, buildWalIndex] at hentry ⊢
      let frameSize := walFrameSize hdr.pageSize.toNat
      have hpos : 0 < frameSize := by simp only [frameSize, walFrameSize, walFrameHeaderSize]; omega
      let allFrames := decodeValidFramesAux hdr frameSize hpos (hdr.checksum1, hdr.checksum2)
        (wal.drop walHeaderSize)
      have hallValid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) allFrames :=
        decodeValidFramesAux_valid hdr (hdr.checksum1, hdr.checksum2) (wal.drop walHeaderSize)
      have hcommEq : CommittedPrefix wal = trimToLastCommit allFrames := by
        unfold CommittedPrefix
        simp [hdec, allFrames, frameSize]
      obtain ⟨rest, hpref⟩ := trimToLastCommit_isPrefix allFrames
      rw [← hpref] at hallValid
      have hcommValid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (CommittedPrefix wal) := by
        rw [hcommEq]
        exact ((validFrameChain_append hdr (hdr.checksum1, hdr.checksum2)
          (trimToLastCommit allFrames) rest).mp hallValid).1
      have hbounds := buildWalIndexAux_bounds hdr (hdr.checksum1, hdr.checksum2) [] 1
        (CommittedPrefix wal) hcommValid (Nat.le_refl 1) (by simp) entry hentry
      obtain ⟨hp, h1, h2⟩ := hbounds
      exact ⟨hp, h1, Nat.le_of_lt_succ (by simpa [Nat.add_comm] using h2)⟩
    · intro db
      exact recover_matches_committed_prefix db wal

/-! ### 4. Theorem 3 (`recover_idempotent`) -/

private theorem recover_empty_pending (disk : Disk) (hpending : disk.pending = [])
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

/--
**Theorem 3 (`recover_idempotent`):**
Because WAL crash recovery is read-only on the durable `.db-wal` image, crashing
before, during, or after recovery (with any `CrashWitness` on an empty pending log)
and re-running `recoverWal` yields the exact same `RecoveredWal` and identical
`LogicalDb`.
-/
theorem recover_idempotent
    (baseDb : LogicalDb) (walDisk : Disk)
    (hpending : walDisk.pending = [])
    (cut : CrashWitness walDisk) :
    recoverWal (VSqlite.Specs.CrashDisk.recover walDisk cut).durable = recoverWal walDisk.durable ∧
    logicalView baseDb (recoverWal (VSqlite.Specs.CrashDisk.recover walDisk cut).durable) =
      logicalView baseDb (recoverWal walDisk.durable) := by
  have hdur := recover_empty_pending walDisk hpending cut
  rw [hdur]
  exact ⟨rfl, rfl⟩

/--
Idempotence of `ExecStep.recover`: running `RECOVER` preserves `recoveredLogicalView`,
and crashing after `RECOVER` and re-running `RECOVER` yields the exact same `LogicalDb`.
-/
theorem recover_step_idempotent
    {s s' : SystemState}
    (henc : encodeWalHeader s.walHeader = Except.ok s.walHeaderBytes)
    (hvalid : ValidFrameChain s.walHeader (s.walHeader.checksum1, s.walHeader.checksum2)
      (CommittedPrefix s.walDisk.durable))
    (htrim : trimToLastCommit (CommittedPrefix s.walDisk.durable) =
      CommittedPrefix s.walDisk.durable)
    (hstep : ExecStep s s')
    (hrec : s' = { s with
      walDisk := { durable := s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable),
                   pending := [] }
      pager := initialState (logicalView s.baseDb (recoverWal s.walDisk.durable))
        s.pager.slots.length s.walHeader.pageSize.toNat
      walIndex := (recoverWal s.walDisk.durable).index
      mxFrame := (recoverWal s.walDisk.durable).mxFrame
      crashed := false
      committedHistory := s'.committedHistory
      ackedHistory := s'.ackedHistory
      activeWriteSet := []
      inFlight := none }) :
    recoveredLogicalView s' = recoveredLogicalView s ∧
    ∀ cut : CrashWitness s'.walDisk,
      logicalView s'.baseDb (recoverWal (VSqlite.Specs.CrashDisk.recover s'.walDisk cut).durable) =
        recoveredLogicalView s := by
  have _ := hstep
  have hdur' : s'.walDisk.durable =
      s.walHeaderBytes ++ encodeWalFrames (CommittedPrefix s.walDisk.durable) := by
    rw [hrec]
  have hpend' : s'.walDisk.pending = [] := by
    rw [hrec]
  have hbase' : s'.baseDb = s.baseDb := by
    rw [hrec]
  have hpos : 0 < walFrameSize s.walHeader.pageSize.toNat := by
    simp only [walFrameSize, walFrameHeaderSize]; omega
  have hcomm' : CommittedPrefix s'.walDisk.durable = CommittedPrefix s.walDisk.durable := by
    rw [hdur']
    have hnil := committedPrefix_of_valid_chain_append s.walHeader s.walHeaderBytes
      (CommittedPrefix s.walDisk.durable) [] henc hvalid
    simp only [List.append_nil] at hnil
    rw [hnil]
    have hauxNil : decodeValidFramesAux s.walHeader (walFrameSize s.walHeader.pageSize.toNat)
        hpos
        (chainChecksum (s.walHeader.checksum1, s.walHeader.checksum2)
          (CommittedPrefix s.walDisk.durable)) [] = [] := by
      unfold decodeValidFramesAux
      split
      · rename_i hle
        simp only [List.length_nil, walFrameSize, walFrameHeaderSize] at hle
        omega
      · rfl
    rw [hauxNil, List.append_nil, htrim]
  have hview : recoveredLogicalView s' = recoveredLogicalView s := by
    unfold recoveredLogicalView
    rw [hbase', recover_matches_committed_prefix, recover_matches_committed_prefix, hcomm']
  refine ⟨hview, fun cut => ?_⟩
  have hcrash := (recover_idempotent s'.baseDb s'.walDisk hpend' cut).2
  rw [hcrash]
  exact hview

/-! ### 5. Helper Lemmas for `crash_refinement_theorem` -/

private theorem applyWriteSet_eq_applyWal (db : LogicalDb) (ws : WriteSet) (frames : List WalFrame)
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
      · simp at hlen
        exact hlen
      · intro i h1 h2
        have hi := hpts (i + 1) (by simp [h1]) (by simp [h2])
        simpa using hi

private theorem applyHistory_append (db : LogicalDb) (h1 h2 : TxHistory) :
    applyHistory db (h1 ++ h2) = applyHistory (applyHistory db h1) h2 := by
  simp [applyHistory, List.foldl_append]

private theorem applyHistory_snoc (db : LogicalDb) (h : TxHistory) (ws : WriteSet) :
    applyHistory db (h ++ [ws]) = applyWriteSet (applyHistory db h) ws := by
  rw [applyHistory_append]
  rfl

private theorem noForgedCommitFrame_nil (hdr : WalHeader) (prev : UInt32 × UInt32) :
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

private theorem bufferWalFrames_writes_after (disk : Disk) (bound offset : Nat)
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
    · simp only [WriteAtOrAfter]
      omega

private theorem bufferWalFrames_durable (disk : Disk) (offset : Nat) (frames : List WalFrame) :
    (bufferWalFrames disk offset frames).durable = disk.durable := by
  induction frames generalizing disk offset with
  | nil => rfl
  | cons f rest ih => exact ih _ _

private theorem bufferWalFrames_stepSync (durable : List Byte) (frames : List WalFrame) :
    (stepSync (bufferWalFrames { durable := durable, pending := [] } durable.length frames)).durable =
      durable ++ encodeWalFrames frames := by
  have happlyEnd : ∀ (file bytes : List Byte), applyWrite file file.length bytes = file ++ bytes := by
    intro file bytes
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
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, applyOp]
        exact happlyEnd _ _
      have h2 : (ops ++ [Op.write (ops.foldl applyOp d).length (encodeWalFrameHeader f.header)] ++
          [Op.write ((ops.foldl applyOp d).length + walFrameHeaderSize) f.pageData]).foldl
          applyOp d = (ops.foldl applyOp d) ++ encodeWalFrame f := by
        rw [List.foldl_append, h1]
        simp only [List.foldl_cons, List.foldl_nil, applyOp]
        have hlen : ((ops.foldl applyOp d) ++ encodeWalFrameHeader f.header).length =
            (ops.foldl applyOp d).length + walFrameHeaderSize := by
          simp [encodeWalFrameHeader_length]
        rw [← hlen, happlyEnd]
        simp [encodeWalFrame, List.append_assoc]
      have hlen2 : (ops.foldl applyOp d).length + (encodeWalFrame f).length =
          ((ops ++ [Op.write (ops.foldl applyOp d).length (encodeWalFrameHeader f.header)] ++
            [Op.write ((ops.foldl applyOp d).length + walFrameHeaderSize) f.pageData]).foldl
            applyOp d).length := by
        rw [h2, List.length_append]
      rw [hlen2, ih, h2]
      simp [encodeWalFrames, List.append_assoc]
  simp only [stepSync]
  rw [bufferWalFrames_durable]
  simpa using hfold durable [] frames

/-! ### 6. Reachable Invariant & Theorem 4 (`crash_refinement_theorem`) -/

private def StateInv (initialDb : LogicalDb) (hdr : WalHeader) (hdrBytes : List UInt8)
    (s : SystemState) : Prop :=
  s.baseDb = initialDb ∧
  s.walHeader = hdr ∧
  s.walHeaderBytes = hdrBytes ∧
  encodeWalHeader hdr = Except.ok hdrBytes ∧
  ∃ (existing : List WalFrame) (H' : TxHistory) (tail : List UInt8),
    IsPrefixOf H' s.committedHistory ∧
    IsPrefixOf s.ackedHistory H' ∧
    ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing ∧
    trimToLastCommit existing = existing ∧
    s.walDisk.durable = hdrBytes ++ encodeWalFrames existing ++ tail ∧
    NoForgedCommitFrame hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) tail ∧
    applyWal initialDb existing = applyHistory initialDb H' ∧
    (s.inFlight = none → s.walDisk.pending = []) ∧
    (s.crashed = false → s.inFlight = none → s.committedHistory = H' ∧ s.ackedHistory = H') ∧
    (∀ pc : PendingCommit, s.inFlight = some pc →
      tail = [] ∧
      s.walDisk = bufferWalFrames { durable := s.walDisk.durable, pending := [] }
        s.walDisk.durable.length pc.frames ∧
      s.committedHistory = H' ++ [pc.writeSet] ∧
      s.ackedHistory = H' ∧
      pc.frames ≠ [] ∧
      ValidFrameChain hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) pc.frames ∧
      trimToLastCommit pc.frames = pc.frames ∧
      WriteSetMatchesFrames pc.writeSet pc.frames)

private theorem stateInv_initial
    (initialDb : LogicalDb) (hdr : WalHeader) (hdrBytes : List UInt8) (capacity : Nat)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes) :
    StateInv initialDb hdr hdrBytes (initialSystemState initialDb hdr hdrBytes capacity) := by
  refine ⟨rfl, rfl, rfl, henc, [], [], [], isPrefixOf_refl [], isPrefixOf_refl [],
    trivial, rfl, ?_, noForgedCommitFrame_nil hdr _, rfl, ?_, ?_, ?_⟩
  · simp [initialSystemState, encodeWalFrames]
  · intro _; rfl
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro pc hpc; simp [initialSystemState] at hpc

private theorem committedPrefix_of_stateInv_parts
    (hdr : WalHeader) (hdrBytes : List UInt8) (existing : List WalFrame) (tail : List UInt8)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (hvalid : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) existing)
    (htrim : trimToLastCommit existing = existing)
    (hnoForged : NoForgedCommitFrame hdr (chainChecksum (hdr.checksum1, hdr.checksum2) existing) tail) :
    CommittedPrefix (hdrBytes ++ encodeWalFrames existing ++ tail) = existing := by
  rw [committedPrefix_of_valid_chain_append hdr hdrBytes existing tail henc hvalid]
  rw [trimToLastCommit_append_of_no_commit existing _ hnoForged]
  exact htrim

private theorem stateInv_step
    {initialDb : LogicalDb} {hdr : WalHeader} {hdrBytes : List UInt8}
    {s s' : SystemState}
    (hinv : StateInv initialDb hdr hdrBytes s)
    (hstep : ExecStep s s') :
    StateInv initialDb hdr hdrBytes s' := by
  rcases hinv with ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
    hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  cases hstep with
  | beginRead hnc hnf _ =>
    exact ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
      hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  | beginWrite hnc hnf _ =>
    exact ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
      hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  | read hnc hnf _ =>
    exact ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
      hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  | write hnc hnf _ =>
    exact ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
      hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  | rollback hnc hnf _ =>
    exact ⟨hbase, hhdr, hhdrB, henc, existing, H', tail,
      hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, hnoPend, hclean, hinFlight⟩
  | commitBuffer hnc hnf hmode hpend hdurExact hne htxValid htxTrim hmatch =>
    rename_i txFrames
    have hcommEq : CommittedPrefix s.walDisk.durable = existing := by
      rw [hdur]
      exact committedPrefix_of_stateInv_parts hdr hdrBytes existing tail henc hvalid htrim hnoForged
    have htailNil : tail = [] := by
      rw [hhdrB, hcommEq] at hdurExact
      rw [hdur] at hdurExact
      have hlen : (hdrBytes ++ encodeWalFrames existing ++ tail).length =
          (hdrBytes ++ encodeWalFrames existing).length := congrArg List.length hdurExact
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨hcommH, hackH⟩ := hclean hnc hnf
    have hdiskEq : s.walDisk = { durable := s.walDisk.durable, pending := [] } := by
      cases hd : s.walDisk with
      | mk d p =>
        simp only [hd] at hpend
        subst hpend
        rfl
    have hbufDur : (bufferWalFrames s.walDisk s.walDisk.durable.length txFrames).durable =
        s.walDisk.durable := bufferWalFrames_durable _ _ _
    refine ⟨hbase, hhdr, hhdrB, henc, existing, H', [], ?_, ?_, hvalid, htrim, ?_,
      noForgedCommitFrame_nil hdr _, happly, ?_, ?_, ?_⟩
    · exact ⟨[s.activeWriteSet], by rw [hcommH]⟩
    · rw [hackH]; exact isPrefixOf_refl H'
    · rw [hbufDur, hdur, htailNil]
    · intro h; simp at h
    · intro _ h; simp at h
    · intro pc hpc
      simp only [Option.some.injEq] at hpc
      subst pc
      refine ⟨rfl, ?_, by rw [hcommH], hackH, hne, ?_, htxTrim, hmatch⟩
      · rw [hbufDur, ← hdiskEq]
      · rw [hhdr, hcommEq] at htxValid
        exact htxValid
  | commitSync hnc hinf =>
    rename_i pc
    obtain ⟨htailNil, hdiskBuf, hcommEq, hackEq, hne, htxValid, htxTrim, hmatch⟩ := hinFlight pc hinf
    have hsyncDur : (stepSync s.walDisk).durable = hdrBytes ++ encodeWalFrames (existing ++ pc.frames) := by
      rw [hdiskBuf, bufferWalFrames_stepSync, hdur, htailNil, List.append_nil, List.append_assoc,
        encodeWalFrames_append]
    have hchain' : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (existing ++ pc.frames) :=
      (validFrameChain_append hdr (hdr.checksum1, hdr.checksum2) existing pc.frames).mpr ⟨hvalid, htxValid⟩
    have htrim' : trimToLastCommit (existing ++ pc.frames) = existing ++ pc.frames :=
      trimToLastCommit_append_of_commit_tail existing pc.frames hne htxTrim
    have happly' : applyWal initialDb (existing ++ pc.frames) =
        applyHistory initialDb (H' ++ [pc.writeSet]) := by
      rw [applyWal_append, happly, applyHistory_snoc]
      exact (applyWriteSet_eq_applyWal (applyHistory initialDb H') pc.writeSet pc.frames hmatch).symm
    refine ⟨hbase, hhdr, hhdrB, henc, existing ++ pc.frames, H' ++ [pc.writeSet], [], ?_, ?_,
      hchain', htrim', ?_, noForgedCommitFrame_nil hdr _, happly', ?_, ?_, ?_⟩
    · rw [hcommEq]; exact isPrefixOf_refl _
    · rw [hcommEq]; exact isPrefixOf_refl _
    · rw [hsyncDur, List.append_nil]
    · intro _; rfl
    · intro _ _; exact ⟨hcommEq, hcommEq⟩
    · intro _ h; simp at h
  | crash cut hcrashHyp =>
    have hcommEq : CommittedPrefix s.walDisk.durable = existing := by
      rw [hdur]
      exact committedPrefix_of_stateInv_parts hdr hdrBytes existing tail henc hvalid htrim hnoForged
    cases hinf : s.inFlight with
    | none =>
      have hpendNil : s.walDisk.pending = [] := hnoPend hinf
      have hdurEq : (VSqlite.Specs.CrashDisk.recover s.walDisk cut).durable = s.walDisk.durable :=
        recover_empty_pending s.walDisk hpendNil cut
      refine ⟨hbase, hhdr, hhdrB, henc, existing, H', tail, hprefComm, hprefAck,
        hvalid, htrim, ?_, hnoForged, happly, ?_, ?_, ?_⟩
      · rw [hdurEq]; exact hdur
      · intro _; rfl
      · intro h _; simp at h
      · intro _ h; simp at h
    | some pc =>
      simp only [hinf] at hcrashHyp
      obtain ⟨htailNil, hdiskBuf, hcommHistEq, hackHistEq, hne, htxValid, htxTrim, hmatch⟩ :=
        hinFlight pc hinf
      rcases hcrashHyp with ⟨postTail, hdurFull, hnoForgedFull⟩ | hnoForgedTail
      · -- Case 1: in-flight COMMIT's frames all survived the crash intact
        have hchain' : ValidFrameChain hdr (hdr.checksum1, hdr.checksum2) (existing ++ pc.frames) :=
          (validFrameChain_append hdr (hdr.checksum1, hdr.checksum2) existing pc.frames).mpr ⟨hvalid, htxValid⟩
        have htrim' : trimToLastCommit (existing ++ pc.frames) = existing ++ pc.frames :=
          trimToLastCommit_append_of_commit_tail existing pc.frames hne htxTrim
        have happly' : applyWal initialDb (existing ++ pc.frames) =
            applyHistory initialDb (H' ++ [pc.writeSet]) := by
          rw [applyWal_append, happly, applyHistory_snoc]
          exact (applyWriteSet_eq_applyWal (applyHistory initialDb H') pc.writeSet pc.frames hmatch).symm
        rw [hhdrB, hcommEq] at hdurFull
        rw [hhdr, hcommEq] at hnoForgedFull
        refine ⟨hbase, hhdr, hhdrB, henc, existing ++ pc.frames, H' ++ [pc.writeSet], postTail,
          ?_, ?_, hchain', htrim', hdurFull, hnoForgedFull, happly', ?_, ?_, ?_⟩
        · rw [hcommHistEq]; exact isPrefixOf_refl _
        · rw [hackHistEq]; exact ⟨[pc.writeSet], rfl⟩
        · intro _; rfl
        · intro h _; simp at h
        · intro _ h; simp at h
      · -- Case 2: in-flight COMMIT was torn/dropped; no forged commit frame in post-crash tail
        let baseDisk : Disk := { durable := s.walDisk.durable, pending := [] }
        have hwrites : ∀ op, op ∈ s.walDisk.pending → WriteAtOrAfter s.walDisk.durable.length op := by
          intro op hop
          rw [hdiskBuf] at hop
          exact bufferWalFrames_writes_after baseDisk s.walDisk.durable.length
            s.walDisk.durable.length pc.frames (Nat.le_refl _) (by simp [baseDisk]) op hop
        let hcut' : CrashWitness (withPending baseDisk s.walDisk.pending) :=
          ⟨cut.selected, cut.torn, cut.applied, cut.selected_sublist, cut.tearing, cut.reordered⟩
        have hsplit := write_ops_after_durable_preserve_prefix baseDisk s.walDisk.pending hwrites hcut'
        have hrecEq : (VSqlite.Specs.CrashDisk.recover s.walDisk cut).durable =
            (VSqlite.Specs.CrashDisk.recover (withPending baseDisk s.walDisk.pending) hcut').durable := rfl
        rw [← hrecEq] at hsplit
        have hboundEq : s.walHeaderBytes.length + (encodeWalFrames existing).length =
            s.walDisk.durable.length := by
          rw [hhdrB, hdur, htailNil, List.append_nil, List.length_append]
        rw [hhdr, hcommEq, hboundEq] at hnoForgedTail
        have hdurPost : (VSqlite.Specs.CrashDisk.recover s.walDisk cut).durable =
            hdrBytes ++ encodeWalFrames existing ++
              (VSqlite.Specs.CrashDisk.recover s.walDisk cut).durable.drop s.walDisk.durable.length := by
          have h1 : baseDisk.durable = hdrBytes ++ encodeWalFrames existing := by
            simp only [baseDisk]
            rw [hdur, htailNil, List.append_nil]
          have h2 : baseDisk.durable.length = s.walDisk.durable.length := rfl
          rw [h2] at hsplit
          simpa only [h1] using hsplit
        refine ⟨hbase, hhdr, hhdrB, henc, existing, H',
          (VSqlite.Specs.CrashDisk.recover s.walDisk cut).durable.drop s.walDisk.durable.length,
          hprefComm, hprefAck, hvalid, htrim, hdurPost, hnoForgedTail, happly, ?_, ?_, ?_⟩
        · intro _; rfl
        · intro h _; simp at h
        · intro _ h; simp at h
  | recover hpend hprefRecComm hprefAckRec happlyRec =>
    rename_i recoveredHist
    have hcommEq : CommittedPrefix s.walDisk.durable = existing := by
      rw [hdur]
      exact committedPrefix_of_stateInv_parts hdr hdrBytes existing tail henc hvalid htrim hnoForged
    rw [hbase, hcommEq] at happlyRec
    refine ⟨hbase, hhdr, hhdrB, henc, existing, recoveredHist, [],
      isPrefixOf_refl recoveredHist, isPrefixOf_refl recoveredHist,
      hvalid, htrim, ?_, noForgedCommitFrame_nil hdr _, happlyRec, ?_, ?_, ?_⟩
    · simp [hhdrB, hcommEq]
    · intro _; rfl
    · intro _ _; exact ⟨rfl, rfl⟩
    · intro _ h; simp at h

private theorem stateInv_trace
    {initialDb : LogicalDb} {hdr : WalHeader} {hdrBytes : List UInt8}
    {s s' : SystemState}
    (hinv : StateInv initialDb hdr hdrBytes s)
    (htrace : ExecTrace s s') :
    StateInv initialDb hdr hdrBytes s' := by
  induction htrace with
  | refl => exact hinv
  | step hstep _ ih => exact ih (stateInv_step hinv hstep)

/--
**Theorem 4 (`crash_refinement_theorem` — Headline Phase 1 Theorem):**
For any reachable state `s` along an `ExecTrace` starting from
`initialSystemState initialDb hdr hdrBytes capacity` with arbitrary `BEGIN`,
`READ`, `WRITE`, `COMMIT`, `ROLLBACK`, `CrashCut` (`CRASH`), and `RECOVER` steps
(under the explicit `NoForgedCommitFrame` hypothesis on crash tails, zero custom
axioms), there exists a transaction history prefix `H'` of `s.committedHistory`
containing every transaction whose `COMMIT` returned `Ok(())` (`s.ackedHistory`),
such that the WAL-first recovered logical database view equals replaying `H'`
onto `initialDb`:

  `logicalView s.baseDb (recoverWal s.walDisk.durable) = applyHistory initialDb H'`.
-/
theorem crash_refinement_theorem
    (initialDb : LogicalDb) (hdr : WalHeader) (hdrBytes : List UInt8) (capacity : Nat)
    (henc : encodeWalHeader hdr = Except.ok hdrBytes)
    (s : SystemState)
    (htrace : ExecTrace (initialSystemState initialDb hdr hdrBytes capacity) s) :
    ∃ H' : TxHistory,
      IsPrefixOf H' s.committedHistory ∧
      IsPrefixOf s.ackedHistory H' ∧
      logicalView s.baseDb (recoverWal s.walDisk.durable) = applyHistory initialDb H' := by
  have hinv := stateInv_trace (stateInv_initial initialDb hdr hdrBytes capacity henc) htrace
  rcases hinv with ⟨hbase, _, _, _, existing, H', tail,
    hprefComm, hprefAck, hvalid, htrim, hdur, hnoForged, happly, _, _, _⟩
  refine ⟨H', hprefComm, hprefAck, ?_⟩
  rw [hbase, recover_matches_committed_prefix, hdur,
    committedPrefix_of_stateInv_parts hdr hdrBytes existing tail henc hvalid htrim hnoForged,
    happly]

end VSqlite.Proofs.WalRecovery
