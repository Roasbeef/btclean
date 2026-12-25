import BtcLean.Impl.ISA.RV64.CoreScriptHashEndCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashExit
import BtcLean.Impl.ISA.RV64.CoreScriptHashPut

/-!
  # The exits of VerifyScript on RV64

  Every way after the copy of the stack ends in the same release code.

  Checked claims:
  * With the bounds of the copy in registers VerifyScript releases both
    stacks and returns with the verdict and the status.
  * A failed locking script and a false top element have the reference
    status.
  * If no script is left to run, the verdict is true unless the caller gave
    a witness that no program uses.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' value code : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- From the last test of the frame to the caller. There is no witness
program to release. -/
theorem leaveCommon (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (cells : ∀ v ∈ R.cells, v ∈ vals) (none : ((104#64 : Word), 8, (0 : Word)) ∈ vals)
    (site : VerifySite (R.closing out' (out' + word (24 * rows'.length))
      (out' + word (24 * cap')) value) (verifyEntry + 934) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 934 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := closeProgram (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold (h.cells _ none)
  exact .code path (verifyExit fixed (same.symm ▸ h.forget cells) ⟨pc, regs⟩ (same ▸ status) next)

/-- The locking script has failed. -/
theorem leaveFailed (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (cells : ∀ v ∈ R.cells, v ∈ vals) (site : VerifySite R.main (verifyEntry + 328) u)
    (value : u.regs 10 = 0) (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 328 := site.pc
  have hold := site.regs
  obtain ⟨b0, b1, b2⟩ := h.copyBounds
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := lockFailed (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold value b0 b1 b2
  exact .code path (verifyExit fixed (same.symm ▸ h.forget cells) ⟨pc, regs⟩ (same ▸ status) next)

/-- The top element after the locking script is false. -/
theorem leaveFalse (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (cells : ∀ v ∈ R.cells, v ∈ vals) (above : Above vals)
    (site : VerifySite R.tested (verifyEntry + 362) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 2 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 362 := site.pc
  have hold := site.regs
  obtain ⟨b0, b1, b2⟩ := h.copyBounds
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := topFalse (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite b0 b1 b2
  refine .code path (verifyExit fixed (same.symm ▸ (h.mark fixed 2#64 above).forget cells)
    ⟨pc, regs⟩ ?_ next)
  rw [same]
  exact (X86.StackReads.four ..).trans (by decide)

/-- The verdict is true. -/
theorem leaveTrue (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (cells : ∀ v ∈ R.cells, v ∈ vals) (none : ((104#64 : Word), 8, (0 : Word)) ∈ vals)
    (above : Above vals) (site : VerifySite R.ended (verifyEntry + 988) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 988 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := acceptedVerdict (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite h.copyBounds
  refine .code path (leaveCommon fixed (same.symm ▸ h.mark fixed 0#64 above) cells none
    ⟨pc, regs⟩ ?_ next)
  rw [same]
  exact (X86.StackReads.four ..).trans (by decide)

/-- No witness program was found, so the witness must be empty. -/
theorem leaveTested (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (cells : ∀ v ∈ R.cells, v ∈ vals) (none : ((104#64 : Word), 8, (0 : Word)) ∈ vals)
    (plain : ((16#64 : Word), 8, (0 : Word)) ∈ vals) (above : Above vals)
    (site : VerifySite R.ended (verifyEntry + 902) u)
    (accept : R.items = [] → ∀ v, VerifyDone p H S base start R mine k 1 0 v →
      Served p lib post v)
    (reject : R.items ≠ [] → ∀ v, VerifyDone p H S base start R mine k 0 42 v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 902 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨names, trail, -⟩ := h.trail
  have gap : Clear R.ranges R.witness 16 := Clear.apart (r := (R.witness, 16)) fixed.witnessClear
  have w0 := trail.keeps.read (fixed.witnessOwned.head 8 (by decide))
    (by simpa using gap.field 0 8 (by decide))
  have w1 := trail.keeps.read (fixed.witnessOwned.field 8 8 (by decide))
    (gap.field 8 8 (by decide))
  obtain ⟨w, path, rest⟩ := witnessTest (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite (h.cells _ plain)
    fixed.witnessRead fixed.witnessEven w0 w1 h.copyBounds
  refine .code path ?_
  by_cases empty : R.items = []
  · obtain ⟨pcW, regsW, same⟩ := (ite_eq_left (fixed.witnessEmpty.mpr empty)).mp rest
    exact leaveTrue fixed (same.symm ▸ h) cells none above ⟨pcW, regsW⟩ (accept empty)
  · obtain ⟨pcW, regsW, same⟩ := (ite_eq_right (mt fixed.witnessEmpty.mp empty)).mp rest
    refine leaveCommon fixed (same.symm ▸ h.mark fixed 42#64 above) cells none ⟨pcW, regsW⟩ ?_
      (reject empty)
    rw [same]
    exact (X86.StackReads.four ..).trans (by decide)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
