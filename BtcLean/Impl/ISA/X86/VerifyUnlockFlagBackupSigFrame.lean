import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigAt
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMemory

/-!
  # The original caller survives the CHECKSIG argument stores

  The interpreter spills the occupied end and initializes the
  local result before pushing four arguments and a return link.
  These stores are outside the retained caller fields and the
  separate P2SH stack interval.

  Checked claims:
  * Both saved register frames retain the same return links.
  * The flag word, witness pointer, checker, optional copy and script origin survive.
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
theorem Original.sigCall {m : Memory} (h : Original flags signature key s m) (array : Word) :
    Original flags signature key s (atCall m sp array) := by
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
