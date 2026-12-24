import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralDepth
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralFrame

/-!
  # Keeping the saved null slot across a literal push

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Preserving the selected reads retains the saved stack and P2SH bit.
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

open VerifyWitness (low)

variable {m out heap : Memory} {flags : Script.Flags} {signature : List UInt8}
  {r : Nat → Word} {a : Word}

/-- The selector, separate outer header and both saved items
still describe the original caller's flag choice. -/
theorem LiteralKeeps.savedZeroKey (h : LiteralKeeps m out)
    (saved : ZeroKeySaved flags signature m) : ZeroKeySaved flags signature out := by
  unfold LiteralKeeps at h
  refine ⟨?_, ?_, fun bit => (saved.2.2 bit).preserve ?_⟩
  · rw [h _ _ (LiteralReadAt.ofLive (held (by decide)) _ _ _ _ _)]
    · exact saved.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := (apply LiteralReadAt.ofLive (held (by decide)) <;>
      exact separate (by decide) (by decide) (by decide))) only [Output.Header, h]
    exact saved.2.1
  intro a k area gap
  exact h _ _ ⟨area, gap _ _ (held (by decide)), gap _ _ (held (by decide)),
    gap _ _ (held (by decide)), gap _ _ (held (by decide)), gap _ _ (held (by decide))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
