import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashInputs

/-!
  # Preserving both stacks across the second opcode read

  The position increment, opcode fetch and operation charge
  leave the 32-bit flag word between the counters unchanged.
  They do not touch the verifier or either stack allocation.

  Checked claims:
  * All four locking input slots survive, including the flags at +104.
  * The three active and two conditional saved elements remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Eval.Copy (NopWrites)

variable {flags : Script.Flags} {signature key : List UInt8} {address : Word}
  {m out : Memory} {r : Nat → Word} {items : StackItems.Items}

/-- The loop writes exclude the checker, execution record,
original program pointer and flags between its two counters. -/
theorem loopInputs (writes : NopWrites sp m out) (h : Eval.InputSlots m sp data (r 1) r) :
    Eval.InputSlots out sp data (r 1) r := by
  have flags : readLE out (sp + 104#64) 4 = readLE m (sp + 104#64) 4 := by
    apply writes
    · exact ⟨separate (by decide) (by decide) (by decide),
        separate (by decide) (by decide) (by decide),
        separate (by decide) (by decide) (by decide)⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  simp (disch := decide) only [Eval.InputSlots, flags, writes.slotRead]
  exact h

/-- The saved selector, header and copied payloads lie outside
the reader and interpreter writes on the next opcode. -/
theorem SavedCopy.loop (h : SavedCopy flags signature key m) (writes : NopWrites sp m out) :
    SavedCopy flags signature key out := by
  refine ⟨?_, ?_, fun bit => (h.2.2 bit).exterior ?_⟩
  · rw [writes.externalRead]
    · exact h.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, writes.externalRead]
    exact h.2.1
  intro a k gap
  exact writes.externalRead (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))

/-- Reading the next opcode preserves the active stack with the
whole backup interval protected, including the fourth spare slot. -/
theorem loopMain (writes : NopWrites sp m out)
    (main : MainStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items) :
    MainStack permissions reserved out sp (Core.SequencePool.headers 4) 4 items := by
  refine main.after ?_ ?_
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, writes.externalRead]
    exact main.header
  intro a k gap
  exact writes.externalRead (gap _ _ (reserved.low (held (by decide))))
    (gap _ _ (reserved.low (held (by decide))))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
