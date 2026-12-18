import SailVerifyKeyHashHashSite

/-!
  # Identifying the paired return at the end of a signature path

  Checked claims:
  * The final continuation is obtained by retiring the actual RET.
    The executable image set remains available in the caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {s t v : State}

/-- A paired signature path ends with the pinned Sail return,
including the final ABI jump to exactly the given state. -/
def SigReturn (s t : State) : Prop :=
  ∃ last, PairedSig s last ∧ PairedReturnIn permissions Images last (· = t)

/-- Any earlier signature path and a checked return determine a paired
execution and preserve the caller's complete set of linked images. -/
theorem ending (images : Loaded permissions Images s.mem)
    (path : SigPath s v) (ret : Returns permissions v (· = t)) :
    SigReturn s t ∧ Loaded permissions Images t.mem := by
  obtain ⟨entered, ran⟩ := SigPath.paired images path
  obtain ⟨last, suffix, actual⟩ := CoreSequence.finish entered .refl ret
  obtain ⟨_, _, steps, _, final, rfl⟩ := ret
  have even := CoreSequence.aligned (checked steps) final.1
  exact ⟨⟨last, (ran even).tail (.inl suffix), actual⟩,
    (CoreSequence.paired entered (checked (steps.tail final))).1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ending

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
