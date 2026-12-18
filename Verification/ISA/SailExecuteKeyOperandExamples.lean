import SailExecuteKeyOperandThrough
import SailExecuteKeyCheckExamples

/-!
  # Measuring both verifier inputs at the linked constructor

  Use the signed and invalid third inputs under the original
  commitment. Each path starts from the same selected transaction
  that supplies its unlocking script.

  Checked claims:
  * Both actual arguments and the selected engine are available
    for every preceding scratch assignment.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture AllFields allCoins signedAll signedAll_fields invalidAll
  invalidAll_fields)

set_option maxRecDepth 65536

/-- Each earlier scratch choice reaches the constructor on the
measured handler invocation, with both argument slices intact. -/
def OperandExample (f : Fixture) : Prop :=
  ThroughOperands f.tx allCoins 2 f.input f.coin f.hash f.signature f.key
      (fun _ t => OperandView t f.tx.body 2 f.input.scriptSig.code.val f.signature f.key) ∧
    ∀ first second third left right, ∃ y result a t,
      VerifyRun f.tx allCoins 2 f.input f.coin f.hash f.signature f.key
        first second third left right y result ∧
      CheckPath f.tx 2 f.input f.hash f.signature f.key result a ∧
      OperandPath f.tx 2 f.input f.hash f.signature f.key a t ∧
      OperandView t f.tx.body 2 f.input.scriptSig.code.val f.signature f.key

private theorem operandsAt {f : Fixture} (fields : AllFields f) : OperandExample f := by
  obtain ⟨⟨_, weight, member⟩, _, spent, _⟩ := fields
  have run := operands_of_weight weight member f.selected spent f.seq f.pk f.size f.same
  exact ⟨run, run.witness⟩

/-- The same verifier entry receives each example's original key
and signature via its pair of measured argument slices. -/
theorem operandExamples : OperandExample signedAll ∧ OperandExample invalidAll :=
  ⟨operandsAt signedAll_fields, operandsAt invalidAll_fields⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
