import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.ExecuteConstructorBuild
import BtcLean.Impl.ISA.X86.ExecuteObjectMove
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The record of the verifier for a witness program on x86-64

  newBaseSegwitSigVerifier calls the same parser as newBaseSigVerifier. After
  the call it copies the record of the parser twice inside its frame. Without
  an error it stores the tag 2 and the record in the result. After an error the
  result is zero.

  Checked claims:
  * The routine reaches its return with these changes of the memory.
  * The result of a run without an error has the tag 2 and the fields of the
    parser.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {sp : Word} {s : State}

/-- The memory after the routine. -/
def segwitResult (m : Memory) (sp : Word) (ok : Bool) : Memory :=
  if ok then
    copyFields (storeLE 1 (blankObject (localCopies m sp) (sp + 408) 36) (sp + 408) 2) (sp + 168)
      (sp + 416) 14
  else blankObject (localCopies m sp) (sp + 408) 36

/-- After the local copies only the result changes. -/
theorem segwitResult_framed (m : Memory) (sp : Word) (ok : Bool) :
    Framed (localCopies m sp) (segwitResult m sp ok) (sp + 408) 288 := by
  cases ok
  · exact blankObject_framed _ _ 36
  intro x n gap
  have apart : DisjointRead (sp + 416) 112 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using! gap.storeField 8 112 (by decide)
  have away : DisjointRead (sp + 408) 1 x n := fun j hj => le_trans (by decide) (gap j hj)
  exact ((copyFields_framed _ _ _ 14 le_rfl _ _ apart).trans (away.read_store _ _)).trans
    (blankObject_framed _ _ 36 _ _ gap)

/-- Without an error the result has the tag 2 and all fields of the parser. -/
theorem segwitResult_filled (m : Memory) (sp : Word) :
    readLE (segwitResult m sp true) (sp + 408) 1 = 2 ∧
      SameFields m (segwitResult m sp true) sp (sp + 416) := by
  constructor
  · rw [segwitResult, ite_eq_left rfl, copyFields_framed _ _ _ _ le_rfl _ _
      (DisjointRead.atOffsets sp (by decide)), Btcd.RiscV.readByte]
    simp [storeLE, BitVec.truncate]
  intro j hj
  have gap : DisjointRead (sp + 408) 288 (sp + 168) 112 := .atOffsets sp (by decide)
  have row := gap.field (8 * j) 8 (by omega)
  have away : DisjointRead (sp + 408) 1 (sp + 168 + word (8 * j)) 8 :=
    fun i hi => le_trans (by decide) (row i hi)
  rw [segwitResult, ite_eq_left rfl, copyFields_word _ _ _ j hj, away.read_store]
  exact (blankObject_framed _ _ 36 _ _ row).trans (localCopies_same m sp j hj)

/-- The two copies of the record of the parser. -/
private theorem locals
    (code : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSegwitSigVerifierBase
      btcdAMD64NewBaseSegwitSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 392) (write : UserSpan p.writable sp 392) :
    CheckedArrives p s fun t => t.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 298 ∧
      t.mem = localCopies s.mem sp ∧ ObjectRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
      t.regs 11 = sp + 168 := by
  have source : UserSpan p.readable (sp + 0) 112 := read.field 0 112 (by decide)
  have upper : UserSpan p.readable (sp + 280) 112 := read.field 280 112 (by decide)
  have first : UserSpan p.writable (sp + 280) 112 := write.field 280 112 (by decide)
  have second : UserSpan p.writable (sp + 168) 112 := write.field 168 112 (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero sp] at source
  have safe := missesText first ex
  have safe' := missesText second ex
  have away : DisjointRead (sp + 280) 112 sp 112 := by
    simpa using (show DisjointRead (sp + 280) 112 (sp + 0) 112 from .atOffsets sp (by decide))
  have apart : DisjointRead (sp + 168) 112 (sp + 280) 112 := .atOffsets sp (by decide)
  have text : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier
      (copyFields s.mem sp (sp + 280) 0) := code
  unfold localCopies
  refine from_pc pc ?_
  x86_block code 154
  simp only [zero_add_word, top]
  generalize sp + 280 = mid at *
  have text : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier
      (copyFields s.mem sp mid 0) := code
  iterate 7
    x86_block text
    simp only [zero_add_word, BitVec.reduceAdd]
    apply copyRangeStep (k := 14) text safe away source first (by decide) (by decide) (by decide)
      (copyFields_framed _ _ _ _ (by decide))
    intro text
  x86_block text 230
  simp only [zero_add_word, top]
  generalize sp + 168 = last at *
  have text : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier
      (copyFields (copyFields s.mem sp mid 14) mid last 0) := text
  iterate 7
    x86_block text
    simp only [zero_add_word, BitVec.reduceAdd]
    apply copyRangeStep (k := 14) text safe' apart upper second (by decide) (by decide) (by decide)
      (copyFields_framed _ _ _ _ (by decide))
    intro text
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The test of the error and the clearing of the result. -/
private theorem cleared
    (code : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSegwitSigVerifierBase
      btcdAMD64NewBaseSegwitSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 298) (top : s.regs 4 = sp)
    (write : UserSpan p.writable (sp + 408) 288) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    {ok : Bool} (test : decide (s.regs 0 = 0) = ok) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64NewBaseSegwitSigVerifierBase + (if ok then 410 else 352) ∧
      t.mem = blankObject s.mem (sp + 408) 36 ∧ ResultRegs s.regs t.regs ∧
      t.fsBase = s.fsBase := by
  have point : CheckedArrives p s fun t =>
      t.pc = btcdAMD64NewBaseSegwitSigVerifierBase + (if ok then 374 else 316) ∧ t.mem = s.mem ∧
        t.fsBase = s.fsBase ∧ ResultRegs s.regs t.regs ∧ t.regs 1 = sp + 408 ∧ t.regs 2 = 4 := by
    refine from_pc pc ?_
    x86_block code
    cases ok
    · rw [ite_eq_right (by simpa using of_decide_eq_false test)]
      x86_block code 316
      simp only [top, zero_add_word]
      exact ⟨(ex.2 316 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    rw [ite_eq_left (by simpa using of_decide_eq_true test)]
    x86_block code 374
    simp only [top, zero_add_word]
    exact ⟨(ex.2 374 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, t, path, at_, heap, seg, regs, t1, t2⟩ := point
  have text := Eval.preserve path code ex
  obtain ⟨u, path', done, regs', seg', last⟩ :=
    zeroResultLoop (site := btcdAMD64NewBaseSegwitSigVerifierBase + (if ok then 374 else 316))
      (by
        cases ok
        · rw [show resultCodeBytes = ISA.region btcdAMD64NewBaseSegwitSigVerifier 316 36 from
            resultCodeBytes_eq.1.trans (by decide +kernel)]
          exact region_mapped text _ _
        rw [show resultCodeBytes = ISA.region btcdAMD64NewBaseSegwitSigVerifier 374 36 from
          resultCodeBytes_eq.1.trans (by decide +kernel)]
        exact region_mapped text _ _)
      (by cases ok <;> exact ex.field _ 36 (by decide +kernel)) (by cases ok <;> decide) write at_
      t1 t2 (regs.2.2.2.1.trans lo) (regs.2.2.2.2.1.trans hi)
  exact ⟨u, path.trans path', by rw [done]; cases ok <;> rfl, by rw [last, heap],
    regs.trans regs', seg'.trans seg⟩

/-- Without an error the routine stores the tag and the record. -/
private theorem published
    (code : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSegwitSigVerifierBase
      btcdAMD64NewBaseSegwitSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 410) (top : s.regs 4 = sp)
    (ptr : s.regs 11 = sp + 168) (read : UserSpan p.readable (sp + 168) 112)
    (write : UserSpan p.writable (sp + 408) 288) :
    CheckedArrives p s fun t => t.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 494 ∧
      t.mem = copyFields (storeLE 1 s.mem (sp + 408) 2) (sp + 168) (sp + 416) 14 ∧
      ResultRegs s.regs t.regs ∧ t.fsBase = s.fsBase := by
  have room : UserSpan p.writable (sp + 416) 112 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using! write.field 8 112 (by decide)
  have tag : UserSpan p.writable (sp + 408) 1 := by simpa using write.field 0 1 (by decide)
  have safe := missesText room ex
  have apart : DisjointRead (sp + 416) 112 (sp + 168) 112 := .atOffsets sp (by decide)
  refine from_pc pc ?_
  x86_block code
  simp only [zero_add_word, top]
  refine ⟨tag, ?_⟩
  have text := code.afterStore 1 2 (missesText tag ex)
  x86_block text 426
  simp only [zero_add_word, top]
  generalize sp + 168 = src at *
  generalize sp + 416 = dst at *
  have text : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier
      (copyFields (storeLE 1 s.mem (sp + 408) 2) src dst 0) := text
  iterate 7
    x86_block text
    simp only [zero_add_word, ptr, BitVec.reduceAdd]
    apply copyRangeStep (k := 14) text safe apart read room (by decide) (by decide) (by decide)
      (copyFields_framed _ _ _ _ (by decide))
    intro text
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The routine reaches one of its two returns. -/
theorem buildSegwit
    (code : Mapped btcdAMD64NewBaseSegwitSigVerifierBase btcdAMD64NewBaseSegwitSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSegwitSigVerifierBase
      btcdAMD64NewBaseSegwitSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSegwitSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 696) (write : UserSpan p.writable sp 696)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    let ok := decide (s.regs 0 = 0)
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64NewBaseSegwitSigVerifierBase + (if ok then 494 else 352) ∧
      t.mem = segwitResult s.mem sp ok ∧ t.regs 4 = sp ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 := by
  intro ok
  have output : UserSpan p.writable (sp + 408) 288 := write.field 408 288 (by decide)
  obtain ⟨_, u, path, next, mem, ⟨u4, _, u14, u46, u47, u0, u3⟩, fs, u11⟩ :=
    locals code ex pc top (by simpa using read.field 0 392 (by decide))
      (by simpa using write.field 0 392 (by decide))
  have text := Eval.preserve path code ex
  obtain ⟨v, path', at_, heap, ⟨v4, _, v14, v46, v47, v11, v0, v3⟩, seg⟩ :=
    cleared text ex next (u4.trans top) output (u46.trans lo) (u47.trans hi)
      (ok := ok) (by rw [u0])
  rw [mem] at heap
  have so_far := path.trans path'
  have low := v46.trans (u46.trans lo)
  have high := v47.trans (u47.trans hi)
  cases test : ok
  · rw [test] at at_
    exact ⟨v, so_far, at_, heap, v4.trans (u4.trans top), v14.trans u14, seg.trans fs, low, high,
      v0.trans u0, v3.trans u3⟩
  rw [test] at at_
  obtain ⟨_, w, path'', done, last, ⟨w4, _, w14, w46, w47, _, w0, w3⟩, tls⟩ :=
    published (Eval.preserve path' text ex) ex at_ (v4.trans (u4.trans top)) (v11.trans u11)
      (read.field 168 112 (by decide)) output
  rw [heap] at last
  exact ⟨w, so_far.trans path'', done, last, w4.trans (v4.trans (u4.trans top)),
    w14.trans (v14.trans u14), tls.trans (seg.trans fs), w46.trans low, w47.trans high,
    w0.trans (v0.trans u0), w3.trans (v3.trans u3)⟩

end BtcLean.Impl.ISA.X86.Execute
