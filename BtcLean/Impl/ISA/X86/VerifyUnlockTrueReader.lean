import BtcLean.Impl.ISA.X86.VerifyUnlockTrueDepth
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReader

/-!
  # Releasing the x86-64 CHECKSIG reader after success

  The full array and the true byte must both remain live across
  the sized deletion of the retained reader buffer.

  Checked claims:
  * The checked final increment reports zero and releases all twenty bytes.
  * The resumed interpreter has retained the array, byte and original caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

open VerifyWitness (low)

/-- The end-of-script code advances the ordinal, reports zero
and releases the retained reader at its full capacity. -/
theorem AtTrue.freeReader (h : AtTrue hash signature key ptr address array v u done next copy deep)
    (size : hash.length = 20) :
    DataAllocation (trueLive array) permissions (Core.SequencePool.reader 20) 20 ∧
    ∃ back, Eval.Payload.ViaDelete permissions (trueLive array) respond
        coreAMD64EvalScriptBase sp (Core.SequencePool.reader 20) 20 next back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1 ∧
      Core.Heap.Preserved (trueLive array) (sp - 8) 8
        (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9)) back.mem := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have access : UserSpan permissions.readable sp 1848 := readable (by decide)
  have ctl := h.control
  have run := Eval.reportBalanced (f := next.flags) (fs := 0x6000) image ex access
    (writable (by decide) (by decide)) ctl.fields.status ctl.one ctl.buffer.1
    ctl.fields.alt.1 ctl.fields.alt.2
    (fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩)
    h.regs.1 h.regs.2.1 (ctl.iter.trans ctl.fields.last.symm) ctl.balanced
  have start : (⟨coreAMD64EvalScriptBase + 723, next.regs, next.flags,
      next.mem, 0x6000⟩ : State) = next := by rw [← h.pc, ← h.tls]
  rw [start] at run
  obtain ⟨_, t, path, cleanup⟩ := run
  have cap := ctl.buffer.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at cap
  have limit : readLE (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9))
      (sp + 304#64) 8 = Core.SequencePool.reader 20 + word 20 :=
    (Eval.final_read (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide))).trans cap
  refine ⟨h.reader, ?_⟩
  exact Eval.Payload.release (low := low) image ex del
    (executable (by decide) (by decide +kernel)) access rfl (by decide)
    (readable (by decide)) (writable (by decide) (by decide))
    path cleanup (by decide) limit (readerRelease _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
