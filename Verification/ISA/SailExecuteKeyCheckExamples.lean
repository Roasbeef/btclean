import SailExecuteKeyCheckWitness
import SailExecuteKeyLiteralExamples

/-!
  # Paired CHECKSIG entry for two measured signatures

  Use the same commitment and key with both spending inputs.
  The claim stops before either signature is checked.

  Checked claims:
  * Each scratch family reaches both operands at the CHECKSIG
    handler in each of the two examples.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture AllFields allCoins signedAll signedAll_fields invalidAll
  invalidAll_fields)

set_option maxRecDepth 65536

/-- Both witnesses keep the handler link and measured operands
from the same paired comparison. -/
def CheckExample (f : Fixture) : Prop :=
  ThroughCheck f.tx allCoins 2 f.input f.coin f.hash f.signature f.key
      (fun a => CheckView a f.tx.body 2 f.signature f.key) ∧
    ∀ first second third left right, ∃ y result a,
      VerifyRun f.tx allCoins 2 f.input f.coin f.hash f.signature f.key
        first second third left right y result ∧
      CheckPath f.tx 2 f.input f.hash f.signature f.key result a ∧
      CheckView a f.tx.body 2 f.signature f.key

private theorem checkAt {f : Fixture} (fields : AllFields f) : CheckExample f := by
  obtain ⟨⟨_, weight, member⟩, _, spent, _⟩ := fields
  have run := check_of_weight weight member f.selected spent f.seq f.pk f.size f.same
  exact ⟨run, run.witness⟩

/-- The signed and invalid transactions reach their actual
CHECKSIG handlers on the original third spent output. -/
theorem checkExamples : CheckExample signedAll ∧ CheckExample invalidAll :=
  ⟨checkAt signedAll_fields, checkAt invalidAll_fields⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.checkExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
