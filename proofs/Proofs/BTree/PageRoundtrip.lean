/-
  Kernel-checked Lean 4 proofs for SQLite3 B-tree slotted-page canonical round-trip
  (`Proofs.BTree.PageRoundtrip`).
  Proves **Theorem 3 (`decodePage_encodePage`)**: `PageInv p → decodePage p.cfg (encodePage p) = .ok p`.
-/
import Specs.BTree.Page
import Proofs.BTree.Cell
import Proofs.BTree.PageDecode
import Proofs.BTree.PageBuf

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-- If `bytes` matches every cell pointer and cell body in `cells`, `decodeCellsAux` recovers `cells`. -/
theorem decodeCellsAux_of_matching (kind : PageKind) (usable contentStart ptrStart : Nat)
    (bytes : List UInt8) :
    ∀ (cells : List CellSlot) (idx : Nat),
      (∀ i (hi : i < cells.length),
        readBeU16At bytes (ptrStart + (idx + i) * 2) = some cells[i].offset) →
      (∀ c ∈ cells,
        0 < c.data.length ∧
        contentStart ≤ c.offset ∧
        c.offset + c.data.length ≤ usable ∧
        isValidCellBytes kind usable c.data = true ∧
        sliceBytes bytes c.offset c.data.length = c.data) →
      decodeCellsAux kind usable contentStart ptrStart bytes cells.length idx = .ok cells := by
  intro cells
  induction cells with
  | nil => intro _ _ _; rfl
  | cons c rest ih =>
      intro idx hptrs hcells
      simp only [List.length_cons, decodeCellsAux]
      have hp0 := hptrs 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hp0
      rw [hp0]
      have ⟨hpos, hge, hle, hval, hslice⟩ := hcells c (by simp)
      have hbounds : (decide (c.offset < contentStart) || decide (usable ≤ c.offset)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbounds, Bool.false_eq_true, ite_false]
      have hsplit : sliceBytes bytes c.offset (usable - c.offset) =
          c.data ++ sliceBytes bytes (c.offset + c.data.length) (usable - c.offset - c.data.length) := by
        calc sliceBytes bytes c.offset (usable - c.offset)
            = sliceBytes bytes c.offset (c.data.length + (usable - c.offset - c.data.length)) := by
                congr 1; omega
          _ = sliceBytes bytes c.offset c.data.length ++
              sliceBytes bytes (c.offset + c.data.length) (usable - c.offset - c.data.length) :=
                sliceBytes_append_split bytes c.offset c.data.length _
          _ = c.data ++ sliceBytes bytes (c.offset + c.data.length) (usable - c.offset - c.data.length) := by
                rw [hslice]
      rw [hsplit]
      have ⟨pc, hpc⟩ := parseCell_of_isValidCellBytes_append kind usable c.data
        (sliceBytes bytes (c.offset + c.data.length) (usable - c.offset - c.data.length)) hval
      rw [hpc]
      have hlenOk : ((c.data.length == 0) || decide (c.offset + c.data.length > usable)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [hlenOk, Bool.false_eq_true, ite_false, hslice, hval, ite_true]
      have hrest := ih (idx + 1)
        (fun i hi => by
          have := hptrs (i + 1) (by simp; omega)
          have heq : idx + 1 + i = idx + (i + 1) := by omega
          simpa [heq] using this)
        (fun c' hc' => hcells c' (by simp [hc']))
      rw [hrest]

/-- If `bytes` matches every freeblock header in `fbs`, `decodeFreeblocksAux` recovers `fbs`. -/
theorem decodeFreeblocksAux_of_matching (usable contentStart : Nat) (hcsPos : 0 < contentStart)
    (bytes : List UInt8) :
    ∀ (fbs : List Freeblock) (fuel : Nat),
      fbs.length ≤ fuel →
      (∀ fb ∈ fbs, minFreeblockSize ≤ fb.size ∧ contentStart ≤ fb.offset ∧ fb.offset + fb.size ≤ usable) →
      FreeblockChainOrdered fbs →
      (∀ i (hi : i < fbs.length),
        let nextOff := if h' : i + 1 < fbs.length then fbs[i + 1].offset else 0
        readBeU16At bytes fbs[i].offset = some nextOff ∧
        readBeU16At bytes (fbs[i].offset + 2) = some fbs[i].size) →
      match fbs with
      | [] => decodeFreeblocksAux usable contentStart bytes fuel 0 = .ok []
      | fb :: _ => decodeFreeblocksAux usable contentStart bytes fuel fb.offset = .ok fbs := by
  intro fbs
  induction fbs with
  | nil => intro fuel _ _ _ _; cases fuel <;> rfl
  | cons fb rest ih =>
      intro fuel hfuel hval hord hhdrs
      dsimp only
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          have ⟨hsz, hge, hle⟩ := hval fb (by simp)
          have hpos : 0 < fb.offset := by omega
          obtain ⟨k, hk⟩ : ∃ k, fb.offset = k + 1 := ⟨fb.offset - 1, by omega⟩
          have ⟨hreadNext, hreadSize⟩ := hhdrs 0 (by simp)
          simp only [List.getElem_cons_zero] at hreadNext hreadSize
          rw [hk]
          simp only [decodeFreeblocksAux]
          rw [← hk]
          have hb1 : (decide (fb.offset < contentStart) || decide (fb.offset + minFreeblockSize > usable)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; unfold minFreeblockSize at *; omega
          simp only [hb1, Bool.false_eq_true, ite_false, hreadNext, hreadSize]
          have hb2 : (decide (fb.size < minFreeblockSize) || decide (fb.offset + fb.size > usable)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hb2, Bool.false_eq_true, ite_false]
          cases rest with
          | nil =>
              have hnext0 : (if h' : 0 + 1 < [fb].length then ([fb])[0 + 1].offset else 0) = 0 := by simp
              rw [hnext0]
              have hzero : ((0 != 0) && decide (0 < fb.offset + fb.size)) = false := rfl
              simp only [hzero, Bool.false_eq_true, ite_false]
              cases f <;> rfl
          | cons fb2 tail =>
              have hnext2 : (if h' : 0 + 1 < (fb :: fb2 :: tail).length then (fb :: fb2 :: tail)[0 + 1].offset else 0) = fb2.offset := by
                simp
              rw [hnext2]
              rcases hord with ⟨hstep, hordRest⟩
              have hb3 : ((fb2.offset != 0) && decide (fb2.offset < fb.offset + fb.size)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                right; omega
              simp only [hb3, Bool.false_eq_true, ite_false]
              have hrest := ih f (by simp at hfuel; omega)
                (fun x hx => hval x (by simp [hx]))
                hordRest
                (fun i hi => by
                  have h := hhdrs (i + 1) (by simp at hi ⊢; omega)
                  simpa using h)
              simp only [hrest]

/-- **Theorem 3 (`decodePage_encodePage`)**: For every valid slotted page `p` satisfying
    `PageInv p`, encoding `p` with `encodePage` and decoding back with `decodePage`
    recovers the exact page `p`. -/
theorem decodePage_encodePage (p : Page) (hinv : PageInv p) :
    decodePage p.cfg (encodePage p) = .ok p := by
  have ⟨hpsLe, hresLe255, husableGe, husablePlus, husableLe⟩ := pageConfig_bounds hinv.cfgValid
  let hdrOff := p.cfg.headerOffset
  let usable := p.cfg.usableSize
  let hdrSize := p.kind.headerSize
  let ptrStart := hdrOff + hdrSize
  let firstFb := match p.freeblocks with | [] => 0 | fb :: _ => fb.offset
  let rawCs := if p.cellContentStart == 65536 then 0 else p.cellContentStart
  let hdrBytes : List UInt8 :=
    [p.kind.toByte] ++ writeBeU16 firstFb ++ writeBeU16 p.cells.length ++
    writeBeU16 rawCs ++ [p.fragmentedFreeBytes] ++
    (match p.rightMostChild with | some rmc => writeBeU32 rmc | none => [])
  have hhdrBytesLen : hdrBytes.length = hdrSize := by
    unfold hdrBytes hdrSize PageKind.headerSize
    cases hrmc : p.rightMostChild with
    | none =>
        have hleaf : p.kind.isInterior = false := by
          have := hinv.rmcMatchesKind; rw [hrmc] at this; exact this.symm
        simp [hleaf, writeBeU16_length]
    | some rmc =>
        have hint : p.kind.isInterior = true := by
          have := hinv.rmcMatchesKind; rw [hrmc] at this; exact this.symm
        simp [hint, writeBeU16_length, writeBeU32_length]
  have hptrEnd : ptrStart + 2 * p.cells.length ≤ p.cellContentStart := hinv.headerBeforeContent
  have hcsLe : p.cellContentStart ≤ usable := hinv.contentWithinUsable
  have husableLePs : usable ≤ p.cfg.pageSize := by omega
  have hhdrSizeGe8 : 8 ≤ hdrSize := by
    unfold hdrSize PageKind.headerSize; cases p.kind <;> simp [PageKind.isInterior]
  have hcsPos : 0 < p.cellContentStart := by omega
  let buf0 := List.replicate p.cfg.pageSize (0 : UInt8)
  let buf1 := patchBytes buf0 0 p.pageOneHeader
  let buf2 := patchBytes buf1 hdrOff hdrBytes
  let buf3 := writeCells ptrStart 0 p.cells buf2
  let buf4 := writeFreeblocks p.freeblocks buf3
  let buf5 := patchBytes buf4 usable p.reservedTrailer
  have hlen0 : buf0.length = p.cfg.pageSize := List.length_replicate
  have hlen1 : buf1.length = p.cfg.pageSize := by
    rw [patchBytes_length buf0 p.pageOneHeader 0 (by rw [hlen0, hinv.pageOneHeaderLen]; omega), hlen0]
  have hlen2 : buf2.length = p.cfg.pageSize := by
    rw [patchBytes_length buf1 hdrBytes hdrOff (by rw [hlen1, hhdrBytesLen]; omega), hlen1]
  have hptrsFit2 : ∀ i < p.cells.length, ptrStart + (0 + i) * 2 + 2 ≤ buf2.length := by
    intro i hi; rw [hlen2]; omega
  have hcellsFit2 : ∀ c ∈ p.cells, c.offset + c.data.length ≤ buf2.length := by
    intro c hc; rw [hlen2]; have := (hinv.cellsValid c hc).2.2.1; omega
  have hlen3 : buf3.length = p.cfg.pageSize := by
    rw [writeCells_length ptrStart 0 p.cells buf2 hptrsFit2 hcellsFit2, hlen2]
  have hfbsFit3 : ∀ fb ∈ p.freeblocks, fb.offset + 4 ≤ buf3.length := by
    intro fb hfb; rw [hlen3]
    have ⟨hsz, _, hhi⟩ := hinv.freeblocksValid fb hfb
    unfold minFreeblockSize at hsz; omega
  have hlen4 : buf4.length = p.cfg.pageSize := by
    rw [writeFreeblocks_length p.freeblocks buf3 hfbsFit3, hlen3]
  have hresFit4 : usable + p.reservedTrailer.length ≤ buf4.length := by
    rw [hlen4, hinv.reservedTrailerLen]; omega
  have hlen5 : buf5.length = p.cfg.pageSize := by
    rw [patchBytes_length buf4 p.reservedTrailer usable hresFit4, hlen4]
  have hslice_page1 : sliceBytes buf5 0 hdrOff = p.pageOneHeader := by
    rw [sliceBytes_patchBytes_disjoint buf4 p.reservedTrailer 0 hdrOff usable hresFit4 (Or.inl (by omega))]
    rw [writeFreeblocks_slice_disjoint p.freeblocks buf3 0 hdrOff hfbsFit3
        (fun fb hfb => Or.inl (by have := (hinv.freeblocksValid fb hfb).2.1; omega))]
    rw [writeCells_slice_disjoint ptrStart 0 p.cells buf2 0 hdrOff hptrsFit2 hcellsFit2
        (fun _ _ => Or.inl (by omega))
        (fun c hc => Or.inl (by have := (hinv.cellsValid c hc).2.1; omega))]
    rw [sliceBytes_patchBytes_disjoint buf1 hdrBytes 0 hdrOff hdrOff
        (by rw [hlen1, hhdrBytesLen]; omega) (Or.inl (by omega))]
    have h := sliceBytes_patchBytes_eq buf0 p.pageOneHeader 0 (by rw [hlen0, hinv.pageOneHeaderLen]; omega)
    rwa [hinv.pageOneHeaderLen] at h
  have hslice_res : sliceBytes buf5 usable p.cfg.reservedBytes = p.reservedTrailer := by
    have h := sliceBytes_patchBytes_eq buf4 p.reservedTrailer usable hresFit4
    rwa [hinv.reservedTrailerLen] at h
  have hslice_hdr : sliceBytes buf5 hdrOff hdrSize = hdrBytes := by
    rw [sliceBytes_patchBytes_disjoint buf4 p.reservedTrailer hdrOff hdrSize usable hresFit4 (Or.inl (by omega))]
    rw [writeFreeblocks_slice_disjoint p.freeblocks buf3 hdrOff hdrSize hfbsFit3
        (fun fb hfb => Or.inl (by have := (hinv.freeblocksValid fb hfb).2.1; omega))]
    rw [writeCells_slice_disjoint ptrStart 0 p.cells buf2 hdrOff hdrSize hptrsFit2 hcellsFit2
        (fun _ _ => Or.inl (by omega))
        (fun c hc => Or.inl (by have := (hinv.cellsValid c hc).2.1; omega))]
    have h := sliceBytes_patchBytes_eq buf1 hdrBytes hdrOff (by rw [hlen1, hhdrBytesLen]; omega)
    rwa [hhdrBytesLen] at h
  have hkindByte : buf5[hdrOff]? = some p.kind.toByte := by
    have h := getElem?_of_sliceBytes buf5 hdrBytes hdrOff hdrSize 0 hslice_hdr (by omega)
    simpa [hdrBytes] using h
  have hfirstFbLt : firstFb < 65536 := by
    change (match p.freeblocks with | [] => 0 | fb :: _ => fb.offset) < 65536
    cases hfb : p.freeblocks with
    | nil => simp
    | cons fb rest =>
        simp only []
        have ⟨hsz, _, hhi⟩ := hinv.freeblocksValid fb (by simp [hfb])
        unfold minFreeblockSize at hsz; omega
  have hread_fb : readBeU16At buf5 (hdrOff + 1) = some firstFb := by
    apply readBeU16At_of_slice buf5 (hdrOff + 1) firstFb hfirstFbLt
    have hsub := sliceBytes_sub buf5 hdrOff hdrSize 1 2 (by omega)
    rw [hslice_hdr] at hsub; rw [← hsub]; simp [hdrBytes, sliceBytes, writeBeU16]
  have hread_cc : readBeU16At buf5 (hdrOff + 3) = some p.cells.length := by
    apply readBeU16At_of_slice buf5 (hdrOff + 3) p.cells.length (by omega)
    have hsub := sliceBytes_sub buf5 hdrOff hdrSize 3 2 (by omega)
    rw [hslice_hdr] at hsub; rw [← hsub]; simp [hdrBytes, sliceBytes, writeBeU16]
  have hrawCsLt : rawCs < 65536 := by
    change (if p.cellContentStart == 65536 then 0 else p.cellContentStart) < 65536
    by_cases h64 : p.cellContentStart = 65536
    · simp [h64]
    · simp [h64]; omega
  have hread_cs : readBeU16At buf5 (hdrOff + 5) = some rawCs := by
    apply readBeU16At_of_slice buf5 (hdrOff + 5) rawCs hrawCsLt
    have hsub := sliceBytes_sub buf5 hdrOff hdrSize 5 2 (by omega)
    rw [hslice_hdr] at hsub; rw [← hsub]; simp [hdrBytes, sliceBytes, writeBeU16]
  have hcsRoundtrip : (if rawCs == 0 then 65536 else rawCs) = p.cellContentStart := by
    change (if (if p.cellContentStart == 65536 then 0 else p.cellContentStart) == 0 then 65536
            else (if p.cellContentStart == 65536 then 0 else p.cellContentStart)) = p.cellContentStart
    by_cases h64 : p.cellContentStart = 65536
    · simp [h64]
    · have hne : p.cellContentStart ≠ 0 := by omega
      simp [h64, hne]
  have hread_frag : buf5[hdrOff + 7]? = some p.fragmentedFreeBytes := by
    have h := getElem?_of_sliceBytes buf5 hdrBytes hdrOff hdrSize 7 hslice_hdr (by omega)
    simpa [hdrBytes, writeBeU16] using h
  have hccDisj : PairwiseDisjoint (p.cells.map (fun c => (c.offset, c.data.length))) :=
    pairwiseDisjoint_append_left hinv.extentsDisjoint
  have hcfCross := pairwiseDisjoint_cross hinv.extentsDisjoint
  have hcellsRead3 := writeCells_readback ptrStart 0 p.cells buf2 hptrsFit2 hcellsFit2
    (fun i hi c hc => Or.inl (by have := (hinv.cellsValid c hc).2.1; omega)) hccDisj
  have hcellsDecode :
      decodeCellsAux p.kind usable p.cellContentStart ptrStart buf5 p.cells.length 0 = .ok p.cells := by
    apply decodeCellsAux_of_matching p.kind usable p.cellContentStart ptrStart buf5
    · intro i hi
      have hptrSlice : sliceBytes buf5 (ptrStart + (0 + i) * 2) 2 = writeBeU16 p.cells[i].offset := by
        rw [sliceBytes_patchBytes_disjoint buf4 p.reservedTrailer _ 2 usable hresFit4 (Or.inl (by omega))]
        rw [writeFreeblocks_slice_disjoint p.freeblocks buf3 _ 2 hfbsFit3
            (fun fb hfb => Or.inl (by have := (hinv.freeblocksValid fb hfb).2.1; omega))]
        exact hcellsRead3.1 i hi
      have hoffLt : p.cells[i].offset < 65536 := by
        have ⟨hpos, _, hhi, _⟩ := hinv.cellsValid p.cells[i] (List.getElem_mem hi); omega
      exact readBeU16At_of_slice buf5 _ p.cells[i].offset hoffLt hptrSlice
    · intro c hc
      have ⟨hpos, hge, hle, hval⟩ := hinv.cellsValid c hc
      refine ⟨hpos, hge, hle, hval, ?_⟩
      rw [sliceBytes_patchBytes_disjoint buf4 p.reservedTrailer c.offset c.data.length usable hresFit4 (Or.inl hle)]
      rw [writeFreeblocks_slice_disjoint p.freeblocks buf3 c.offset c.data.length hfbsFit3
          (fun fb hfb => by
            have hdisj := hcfCross (c.offset, c.data.length) (List.mem_map_of_mem hc)
              (fb.offset, fb.size) (List.mem_map_of_mem hfb)
            have hsz := (hinv.freeblocksValid fb hfb).1
            unfold IntervalsDisjoint at hdisj ⊢
            unfold minFreeblockSize at hsz; omega)]
      exact hcellsRead3.2 c hc
  have hfbsLenLe : p.freeblocks.length ≤ usable / minFreeblockSize := by
    have h := freeblock_chain_length_bound p.freeblocks p.cellContentStart usable
      hinv.freeblocksValid hinv.freeblocksOrdered
    unfold minFreeblockSize at h ⊢; omega
  have hfbsRead4 := writeFreeblocks_readback p.freeblocks buf3
    (fun fb hfb => by
      have ⟨hsz, _, hhi⟩ := hinv.freeblocksValid fb hfb
      exact ⟨hsz, by rw [hlen3]; omega⟩)
    hinv.freeblocksOrdered
  have hfbsDecode :
      decodeFreeblocksAux usable p.cellContentStart buf5 (usable / minFreeblockSize) firstFb =
        .ok p.freeblocks := by
    have h := decodeFreeblocksAux_of_matching usable p.cellContentStart hcsPos buf5
      p.freeblocks (usable / minFreeblockSize) hfbsLenLe hinv.freeblocksValid hinv.freeblocksOrdered
      (fun i hi => by
        have hslice4 := hfbsRead4 i hi
        have ⟨hsz, _, hhi⟩ := hinv.freeblocksValid p.freeblocks[i] (List.getElem_mem hi)
        have hslice5 : sliceBytes buf5 p.freeblocks[i].offset 4 =
            writeBeU16 (if h' : i + 1 < p.freeblocks.length then p.freeblocks[i + 1].offset else 0) ++
            writeBeU16 p.freeblocks[i].size := by
          rw [sliceBytes_patchBytes_disjoint buf4 p.reservedTrailer _ 4 usable hresFit4
              (Or.inl (by unfold minFreeblockSize at hsz; omega))]
          exact hslice4
        have hnextLt : (if h' : i + 1 < p.freeblocks.length then p.freeblocks[i + 1].offset else 0) < 65536 := by
          split
          · rename_i h'
            have ⟨hs', _, hh'⟩ := hinv.freeblocksValid p.freeblocks[i + 1] (List.getElem_mem h')
            unfold minFreeblockSize at hs'; omega
          · omega
        have hszLt : p.freeblocks[i].size < 65536 := by
          have := (hinv.freeblocksValid p.freeblocks[i] (List.getElem_mem hi)).2.1; omega
        constructor
        · apply readBeU16At_of_slice buf5 _ _ hnextLt
          have hsub := sliceBytes_sub buf5 p.freeblocks[i].offset 4 0 2 (by omega)
          simp only [Nat.add_zero] at hsub
          rw [hslice5] at hsub; rw [← hsub]; simp [sliceBytes, writeBeU16]
        · apply readBeU16At_of_slice buf5 _ _ hszLt
          have hsub := sliceBytes_sub buf5 p.freeblocks[i].offset 4 2 2 (by omega)
          rw [hslice5] at hsub; rw [← hsub]; simp [sliceBytes, writeBeU16])
    cases hfb : p.freeblocks with
    | nil => simp only [firstFb, hfb] at h ⊢; exact h
    | cons fb rest => simp only [firstFb, hfb] at h ⊢; exact h
  change decodePage p.cfg buf5 = .ok p
  unfold decodePage
  have hcfgLen : (!p.cfg.isValid || buf5.length != p.cfg.pageSize) = false := by
    simp [hinv.cfgValid, hlen5]
  simp only [hcfgLen, Bool.false_eq_true, ite_false]
  rw [hkindByte]
  simp only [pageKind_fromByte_toByte]
  rw [hread_fb, hread_cc, hread_cs, hread_frag]
  simp only [hcsRoundtrip]
  have hfinish :
      (if (decide (ptrStart + 2 * p.cells.length > p.cellContentStart) ||
           decide (p.cellContentStart > usable)) = true then
         Except.error Error.corrupt
       else
         match decodeCellsAux p.kind usable p.cellContentStart ptrStart buf5 p.cells.length 0 with
         | Except.error _ => Except.error Error.corrupt
         | Except.ok cells =>
             match decodeFreeblocksAux usable p.cellContentStart buf5 (usable / minFreeblockSize) firstFb with
             | Except.error _ => Except.error Error.corrupt
             | Except.ok freeblocks =>
                 let p' : Page := {
                   cfg := p.cfg, kind := p.kind, rightMostChild := p.rightMostChild,
                   cellContentStart := p.cellContentStart, fragmentedFreeBytes := p.fragmentedFreeBytes,
                   cells := cells, freeblocks := freeblocks,
                   pageOneHeader := sliceBytes buf5 0 hdrOff,
                   reservedTrailer := sliceBytes buf5 usable p.cfg.reservedBytes }
                 if pairwiseDisjointBool p'.allExtents then Except.ok p' else Except.error Error.corrupt) =
      Except.ok p := by
    have hboundsOk : (decide (ptrStart + 2 * p.cells.length > p.cellContentStart) ||
                      decide (p.cellContentStart > usable)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hboundsOk, Bool.false_eq_true, ite_false]
    rw [hcellsDecode, hfbsDecode]
    simp only [hslice_page1, hslice_res]
    have hdisjBool : pairwiseDisjointBool p.allExtents = true :=
      (pairwiseDisjointBool_iff p.allExtents).mpr hinv.extentsDisjoint
    simp only [hdisjBool, ite_true]
  cases hrmc : p.rightMostChild with
  | none =>
      have hleaf : p.kind.isInterior = false := by
        have := hinv.rmcMatchesKind; rw [hrmc] at this; exact this.symm
      simp only [hleaf, Bool.false_eq_true, ite_false]
      rw [← hrmc]; exact hfinish
  | some rmc =>
      have hint : p.kind.isInterior = true := by
        have := hinv.rmcMatchesKind; rw [hrmc] at this; exact this.symm
      have hhdr12 : hdrSize = 12 := by unfold hdrSize PageKind.headerSize; simp [hint]
      have hreadRmc : readBeU32At buf5 (p.cfg.headerOffset + 8) = some rmc := by
        apply readBeU32At_of_slice buf5 (p.cfg.headerOffset + 8) rmc
        have hsub := sliceBytes_sub buf5 hdrOff hdrSize 8 4 (by omega)
        rw [hslice_hdr] at hsub; rw [← hsub]
        simp [hdrBytes, hrmc, sliceBytes, writeBeU16, writeBeU32]
      simp only [hint, ite_true]
      rw [hreadRmc]
      simp only []
      rw [← hrmc]; exact hfinish

end VSqlite.Proofs.BTree
