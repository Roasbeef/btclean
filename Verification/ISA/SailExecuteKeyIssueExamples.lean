import SailExecuteKeyIssueAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashAll
import BtcLean.Impl.ISA.Spend.LegacyHashAllRejected

/-!
  # Both actual parse failures at the common result test

  The third input has a matching commitment in both examples.
  The signature on one contains only its signing byte. In the
  other example an invalid key fails before signature parsing.

  Checked claims:
  * Both service paths reach zero for every permitted scratch
      assignment and agree with the independent Script rejection.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture allCoins emptyAll emptyAll_fields failedKeyAll
  failedKeyAll_fields RejectFields)

set_option maxRecDepth 65536

private theorem rejectedAt {f : Fixture} {coins : List Coin}
    (fields : RejectFields f) (count : coins.length = 3)
    (spent : coins[2]? = some f.coin) :
    IssueAgreement f.tx coins 2 f.input f.coin f.hash f.signature f.key := by
  obtain ⟨⟨_, weight, member⟩, inputs, _, bad⟩ := fields
  exact issueAgreement_of_weight weight member (count.trans inputs.symm)
    f.selected spent f.seq f.pk f.size f.same
    (bad.imp_right fun empty => by rw [empty]; rfl)

/-- A failed key and a method-only signature reach zero at the
handler on the corresponding selected transaction. -/
theorem issueExamples :
    IssueAgreement emptyAll.tx allCoins 2 emptyAll.input emptyAll.coin
        emptyAll.hash emptyAll.signature emptyAll.key ∧
    IssueAgreement failedKeyAll.tx (allCoins.set 2 failedKeyAll.coin) 2
        failedKeyAll.input failedKeyAll.coin failedKeyAll.hash
        failedKeyAll.signature failedKeyAll.key :=
  ⟨rejectedAt emptyAll_fields.2.2 rfl rfl, rejectedAt failedKeyAll_fields.2.2 rfl rfl⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.issueExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
