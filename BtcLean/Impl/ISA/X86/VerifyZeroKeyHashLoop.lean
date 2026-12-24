import BtcLean.Impl.ISA.X86.VerifyNullHashLoop
import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashLoop

/-!
  # Retaining the empty-key stack across the locking reader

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

variable {flags : Script.Flags} {signature : List UInt8} {address : Word}
  {m out : Memory} {r : Nat → Word} {items : StackItems.Items}

/-- The saved selector, header and copied key lie outside
the reader and interpreter writes on the next opcode. -/
theorem ZeroKeySaved.loop (h : ZeroKeySaved flags signature m) (writes : NopWrites sp m out) :
    ZeroKeySaved flags signature out := by
  refine ⟨?_, ?_, fun bit => (h.2.2 bit).exterior ?_⟩
  · rw [writes.externalRead]
    · exact h.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, writes.externalRead]
    exact h.2.1
  intro a k gap
  exact writes.externalRead (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
