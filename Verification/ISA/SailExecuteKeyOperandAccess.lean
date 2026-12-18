import SailExecuteKeyOperandText

/-!
  # The paired CHECKSIG instruction and return permissions

  Within the two certified images the handler and both helper
  calls use the ordinary RAM policy.

  Checked claims:
  * The paired path retains the checked caller and each exact return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ram ordinary)

set_option maxRecDepth 65536

variable {s t : State}

/-- Every operand step has the ordinary client's permissions. -/
theorem operandAllowed : operandPolicy.Within permissions :=
  ⟨(images_within ram OperandImages).1, within.2⟩

/-- A client segment in the handler or stack helper reaches the
same aligned endpoint in the ordinary and paired executions. -/
theorem operandStep (loaded : Loaded ram OperandImages s.mem)
    (path : CheckedTrace operandPolicy s t) (even : t.pc.toNat % 2 = 0) :
    CheckedTrace permissions s t ∧ Relation.ReflTransGen (PairedIn ram OperandImages) s t :=
  ⟨path.mono operandAllowed, paired_segment ordinary operandGap loaded path even⟩

/-- Both models return to the same caller after the stack pop. -/
theorem operandReturn (loaded : Loaded ram OperandImages s.mem)
    (run : Returns operandPolicy s (· = t)) :
    Returns permissions s (· = t) ∧ PairedReturnIn ram OperandImages s (· = t) := by
  refine ⟨?_, paired_end ordinary operandGap loaded run⟩
  obtain ⟨before, after, path, ret, last, same⟩ := run
  exact ⟨before, after, path.mono operandAllowed, ret, liftStep operandAllowed last, same⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandAllowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandStep
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
