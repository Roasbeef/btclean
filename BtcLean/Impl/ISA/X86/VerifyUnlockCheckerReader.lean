import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerStack

/-!
  # Release the reader after a false CHECKSIG

  The last opcode consumed the script without an execution error.
  The interpreter clears the error field and frees the capacity
  retained by the empty reader.

  Checked claims:
  * The checked cursor increment and status path reach a real
    sized delete with the original twenty-byte allocation.
  * The concrete reply resumes at the interpreter epilogue and
    preserves the array plus the live caller outside the link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The end-of-script code advances the ordinal, reports zero
and releases the retained reader at its full capacity. -/
theorem AtFalse.freeReader (h : AtFalse hash signature key ptr address array v u next copy deep)
    (size : hash.length = 20) :
    ∃ back, Eval.Payload.ViaDelete permissions (withRegion live array 96) respond
        coreAMD64EvalScriptBase sp (reader 20) 20 next back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1 ∧
      Core.Heap.Preserved (withRegion live array 96) (sp - 8) 8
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
      (sp + 304#64) 8 = reader 20 + word 20 :=
    (Eval.final_read (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide))).trans cap
  exact Eval.Payload.release (low := low) image ex del
    (executable (by decide) (by decide +kernel)) access rfl (by decide)
    (readable (by decide)) (writable (by decide) (by decide))
    path cleanup (by decide) limit (readerRelease _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
