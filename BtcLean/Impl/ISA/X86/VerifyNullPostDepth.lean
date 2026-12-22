import BtcLean.Impl.ISA.X86.VerifyNullPostFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # The single empty x86-64 CHECKSIG result passes the stack limit

  The helper's result byte was false, but the interpreter itself is still
  running. One empty vector remains in the original four-slot array.

  Checked claims:
  * The verified false push reaches the final loop increment.
  * The interpreter still has its incoming frame and exact reader fields.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {origin done t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked CHECKSIG publishes a sole null result and reaches
the final loop increment with both saved callers. -/
structure NullFalseItem (flags : Script.Flags) (hash key : List UInt8)
    (origin done next : State) : Prop where
  /-- The key release and null jump precede the checked publication and depth test. -/
  via : ∃ t, NullSignatureConsumed flags hash key origin done t ∧
    CheckedTrace permissions t next ∧ next.mem = falseMemory t.mem (Core.SequencePool.headers 4)
  /-- The final increment is next. -/
  pc : next.pc = coreAMD64EvalScriptBase + 723
  /-- The segment base remains unchanged. -/
  tls : next.fsBase = 0x6000
  /-- The frame and script registers remain intact. -/
  regs : Eval.Live sp (registers 6) next.regs
  /-- The main vector now holds one item in four slots. -/
  head : Core.Output.Header next.mem (sp + 1984#64) (Core.SequencePool.headers 4)
    (Core.SequencePool.headers 4 + 24) (Core.SequencePool.headers 4 + 96#64)
  /-- The sole item is null and empty. -/
  item : Core.Output.Header next.mem (Core.SequencePool.headers 4) 0 0 0
  /-- The final cursor and reader values survived. -/
  control : FalseControl next.mem
  /-- The live script and loader bytes are available. -/
  source : NullSource hash next.mem true
  /-- Both incoming return frames are intact. -/
  caller : NullOriginal flags key origin next.mem

/-- The null jump leads to the checked publication of false
and an ordinary continuation with one live empty item. -/
theorem NullSignatureConsumed.limit
    (h : NullSignatureConsumed flags hash key origin done t)
    (size : hash.length = 20) :
    ∃ next, NullFalseItem flags hash key origin done next := by
  obtain ⟨placed, trace, pc, tls, regs, mem⟩ := h.push size
  have src := h.start.source.after h.readAfter.1
  have control := h.control
  obtain ⟨head, item⟩ := h.falseSlot
  have caller := h.callerAfter
  rw [← mem] at src control head item caller
  obtain ⟨next, steps, point, seg, liveRegs, keep⟩ :=
    control.depth (src.inputCode size).1 pc regs head
  refine ⟨next, ⟨t, h, trace.trans steps, keep.trans mem⟩, point,
    seg.trans tls, liveRegs, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rwa [keep]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
