import SailExecuteKeyBooleanText

/-!
  # The paired RV64 equality frame and finite returns

  Retain all certified intervals across the one-byte service.
  Restrict each fetched step while keeping the original checked
  caller at both endpoints.

  Checked claims:
  * The existing allocation contract protects every verification image.
  * A restricted trace or return gives the paired states and the
    ordinary checked result.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior priorSpan permissions)
open PushFixture (ram ordinary)

set_option maxRecDepth 65536

variable {s t : State}

/-- The restricted verification accesses are valid client accesses. -/
theorem booleanAllowed : booleanPolicy.Within permissions :=
  ⟨(images_within ram BooleanImages).1, within.2⟩

/-- The true-byte callback protects every instruction used by
the equality and verification callers. -/
theorem booleanProtected (a : Word) (bytes : Array (BitVec 8)) (image : BooleanImages a bytes) :
    Span (prior 6) a bytes.size := by
  cases image <;> exact priorSpan (by decide +kernel)

/-- A verification segment ending on a halfword boundary gives
the ordinary checked trace and its paired Sail path together. -/
theorem booleanStep (loaded : Loaded ram BooleanImages s.mem)
    (path : CheckedTrace booleanPolicy s t) (even : t.pc.toNat % 2 = 0) :
    CheckedTrace permissions s t ∧ Relation.ReflTransGen (PairedIn ram BooleanImages) s t :=
  ⟨path.mono booleanAllowed, paired_segment_closed ordinary booleanClosed loaded path even⟩

/-- The verified return jumps to the same reached caller in the
restricted trace and the paired path. -/
theorem booleanReturn (loaded : Loaded ram BooleanImages s.mem)
    (run : Returns booleanPolicy s (· = t)) :
    Returns permissions s (· = t) ∧ PairedReturnIn ram BooleanImages s (· = t) := by
  refine ⟨?_, paired_end_closed ordinary booleanClosed loaded run⟩
  obtain ⟨before, after, path, ret, last, same⟩ := run
  exact ⟨before, after, path.mono booleanAllowed, ret, liftStep booleanAllowed last, same⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanAllowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanProtected
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanStep
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
