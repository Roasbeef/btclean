import BtcLean.Impl.ISA.X86.VerifyNullSigMemory
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigFrame

/-!
  # The P2SH backup across the helper call

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The final CALL keeps both caller frames, checker and conditional stack copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s : State}

variable {flags : Script.Flags} {signature key : List UInt8}

open Eval.CheckSig (atCall atCallRead)

/-- CHECKSIG setup preserves the original four input slots, the
conditional P2SH copy and the two saved register frames. -/
theorem NullOriginal.sigCall {m : Memory} (h : NullOriginal flags key s m) (array : Word) :
    NullOriginal flags key s (atCall m sp array) := by
  have slots : Eval.InputSlots (atCall m sp array) sp data (s.regs 1) s.regs := by
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Eval.InputSlots, atCallRead]
    exact h.inputs
  refine ⟨slots, slots.2.2.2.trans (h.inputs.2.2.2.symm.trans h.flagsWord), ?_, ?_⟩
  · refine ⟨?_, ?_, fun onFlag => (h.saved.2.2 onFlag).exterior ?_⟩
    · rw [atCallRead]
      · exact h.saved.1
      all_goals exact separate (by decide) (by decide) (by decide)
    · simp (disch := exact separate (by decide) (by decide) (by decide)) only
        [Core.Output.Header, atCallRead]
      exact h.saved.2.1
    intro a k outside
    exact atCallRead _ _ (outside _ _ (held (by decide))) (outside _ _ (held (by decide)))
      (outside _ _ (held (by decide)))
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [CallerFrame, Eval.Retained, Verify.Saved, Verify.Inputs, atCallRead]
  exact h.caller

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
