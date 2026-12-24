import BtcLean.Impl.ISA.X86.VerifyZeroKeyPostFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # The stack limit after a false result for an empty key

  One item is below the 1000-element limit, so the loop continues to
  its final increment.

  Checked claims:
  * The sole live item is the null result.
  * The final cursor, reader and conditional depth are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {flags : Script.Flags} {origin done t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked CHECKSIG publishes a sole null result and reaches
the final loop increment with both saved callers. -/
structure ZeroKeyFalseItem (flags : Script.Flags) (hash signature : List UInt8)
    (origin done next : State) : Prop where
  /-- Both operand pops precede the checked publication and depth test. -/
  via : ∃ t, ZeroKeyPopped flags hash signature origin done t ∧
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
  source : Source hash next.mem
  /-- Both incoming return frames are intact. -/
  caller : ZeroKeyOriginal flags signature origin next.mem

/-- The empty array leads to the checked publication of false and an
ordinary continuation with one live empty item. -/
theorem ZeroKeyPopped.limit
    (h : ZeroKeyPopped flags hash signature origin done t)
    (size : hash.length = 20) :
    ∃ next, ZeroKeyFalseItem flags hash signature origin done next := by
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
