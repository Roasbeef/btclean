import SailExecuteKeyVerifyAgreement
import SailExecuteKeyLiteralExamples

/-!
  # Public rejection after changing the selected commitment

  Keep the original payment, inputs and signatures. Replace just
  the first byte of the third spent output’s key commitment.

  Checked claims:
  * Both signed and invalid signatures reach the same checked error
    on both RV64 callers for every paired scratch assignment.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture AllFields signedAll signedAll_fields invalidAll
  invalidAll_fields)
open Spend.KeyHashBoundary (changeFirst changeFirst_ne)

set_option maxRecDepth 65536

/-- A mismatch on the selected coin is enough to reject at both
interfaces and in Script independently of signature verification. -/
def RejectExample (f : Fixture) : Prop :=
  Script.scriptCheck .none (changedCoins f) 2 f.tx = false ∧
    RejectionAgreement f.tx (changedCoins f) 2 f.input (changedCoin f)
      (changeFirst f.hash) f.signature f.key false

private theorem rejectAt {f : Fixture} (fields : AllFields f) : RejectExample f := by
  obtain ⟨⟨_, weight, member⟩, ordered, _⟩ := fields
  obtain ⟨size, ne⟩ := changeFirst_ne f.size
  have diff : Hash160.hash160 f.key.data ≠ changeFirst f.hash := by
    rw [f.same]
    exact ne
  obtain ⟨verdict, result⟩ := rejectionAgreement_of_weight
    (coins := changedCoins f) (coin := changedCoin f) weight member
    (by simpa [changedCoins] using ordered) f.selected rfl f.seq rfl size diff
  rw [verdict] at result
  exact ⟨verdict, result⟩

/-- Both third-input examples return the public equality error when
the selected coin commits to a different hash. -/
theorem rejectExamples : RejectExample signedAll ∧ RejectExample invalidAll :=
  ⟨rejectAt signedAll_fields, rejectAt invalidAll_fields⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.rejectExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
