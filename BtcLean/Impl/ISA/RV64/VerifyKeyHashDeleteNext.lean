import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadSize
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteResume

/-!
  # The next retained interval in RV64 FindAndDelete

  The checked reader and the branch back to the loop identify
  the complete token that the following append must retain.

  Checked claims:
  * DeleteView.next returns to the loop with the exact new iterator.
  * DeleteView.finish reaches the final count test with the full result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reading one complete opcode and its data advances the second
cursor while retaining the old start for the next inline copy. -/
theorem DeleteView.next (h : DeleteView hash signature kept data r idx s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 282)
    (regs : Remaining r s.regs idx kept.length removed)
    (size : hash.length = 20) (cursor : DeleteCursor idx) (lt : idx < 25)
    (width : n = if idx = 2 then 21 else 1) (fit : kept.length ≤ 25) :
    CheckedArrives permissions s (fun t =>
      Framed s.mem t.mem deleteScratch 336 ∧
      DeleteLoop hash signature kept data r idx (idx + n) removed t) := by
  obtain ⟨u, path, pc, keep, same, read⟩ := h.reader site regs size cursor.bound
  obtain ⟨success, moved⟩ := readSize size cursor lt width read
  have view := h.read same fit moved
  have code := view.inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨t, run, last, args, mem⟩ :=
    deleteAdvance code (executable .findAndDelete (by decide +kernel)) keep.1 success fit
  rw [← pc] at run
  refine ⟨t, path.trans run, mem.symm ▸ readerFrame same, last, ?_, ?_, args, ?_, ?_⟩
  all_goals rw [mem]
  · exact view.inputs
  · exact view.saved
  · exact view.locals
  exact view.result

/-- Reading at the end reaches the count test with the iterator
unchanged and the completed temporary script still available. -/
theorem DeleteView.finish (h : DeleteView hash signature kept data r 25 s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 282)
    (regs : Remaining r s.regs 25 kept.length removed)
    (size : hash.length = 20) (fit : kept.length ≤ 25) :
    CheckedArrives permissions s (fun t =>
      Framed s.mem t.mem deleteScratch 336 ∧ t.pc = coreRV64FindAndDeleteBase + 536 ∧
      Remaining r t.regs 25 kept.length removed ∧
      DeleteView hash signature kept data r 25 t.mem) := by
  obtain ⟨u, path, pc, keep, same, read⟩ := h.reader site regs size (by decide)
  obtain ⟨fail, moved⟩ := readFinished size read
  have view := h.read same fit moved
  have code := view.inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨t, run, last, args, mem⟩ :=
    deleteEnd code (executable .findAndDelete (by decide +kernel)) fail
  rw [← pc] at run
  exact ⟨t, path.trans run, mem.symm ▸ readerFrame same, last, args.symm ▸ keep,
    mem.symm ▸ view⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
