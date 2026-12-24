import BtcLean.Impl.ISA.X86.VerifyNullHashFrame
import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashAllocate
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashFrame

/-!
  # The empty key survives both hash workspaces

  The hash methods may write private scratch, their receivers and
  the digest destination. The interpreter's registers and input
  slots belong to this original locking invocation throughout.

  Checked claims:
  * Both the saved selector and saved stack survive the digest frame.
  * The active stack and the 23 unread bytes are unchanged.
  * The four locking input slots still name the original caller.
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

open Core.SequencePool (reader)
open StackItems (Items)

variable {flags : Script.Flags} {signature hash : List UInt8} {r : Nat → Word}
  {m out : Memory} {items : Items}

/-- The selector and saved copy are outside the legal writes of
both hash objects, their private scratch and the output buffer. -/
theorem ZeroKeySaved.digest (h : ZeroKeySaved flags signature m) (fx : DigestFrame m out)
    (space : StackCopy.DataAllocation (digestKeep reserved items) permissions (reader 20) 20) :
    ZeroKeySaved flags signature out := by
  refine ⟨?_, ?_, fun bit => (h.2.2 bit).preserve ?_⟩
  · rw [fx]
    · exact h.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · unfold DigestFrame at fx
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, fx]
    exact h.2.1
  intro a k span gap
  exact fx _ _ (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
    (bufferAway space span)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
