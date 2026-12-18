import SailExecuteKeyBuildView

/-!
  # The verifier output at the original opcode

  Start at the measured two pushes and retain every original
  service choice through both verifier returns.

  Checked claims:
  * On a matching commitment the constructor returns the
      measured verifier or the cleared object.
  * The original checked path reaches the same handler.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory KeyParserEntry Parsed ParseReturned VerifierSelected
  VerifierRecord)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P Q : State → UInt8 → Prop}

/-- All admitted replies lead back to the handler through the
actual selected arm and the paired constructor return. -/
def ThroughBuild (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → UInt8 → Prop) : Prop :=
  ThroughReply tx coins i input coin h signature key fun t _ w method =>
    ∃ y b d, BuildPath t w y b d ∧ next d method

/-- Every matching weighted caller reaches its measured verifier
or cleared object with both links and the selected transaction. -/
theorem build_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughBuild tx coins i input coin h signature key fun d method =>
      BuildView d tx.body i h signature key method := by
  have bounds := Spend.TxLimits.of_weight weight member
  apply (reply_of_weight weight member selected spent unlock pk size same).extend
  intro result a s t u out method v w caller ops path ret _
  obtain ⟨y, b, d, built⟩ := buildVerifier ret path.entry.encoding.parser unlock size
  exact ⟨y, b, d, built, built.read ret path bounds selected unlock size⟩

/-- Each continuation receives the original caller and all paired
returns on exactly the same selected input. -/
theorem ThroughBuild.extend
    (run : ThroughBuild tx coins i input coin h signature key P)
    (step : ∀ result a s t u out method v w y b d,
      CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a s →
      ParsePath tx i input h signature key a s t u out method →
      ParserReturn t v w method signature key →
      BuildPath t w y b d → P d method → Q d method) :
    ThroughBuild tx coins i input coin h signature key Q := by
  apply ThroughReply.extend run
  rintro result a s t u out method v w caller ops path ret ⟨y, b, d, built, next⟩
  exact ⟨y, b, d, built,
    step result a s t u out method v w y b d caller ops path ret built next⟩

/-- The paired constructor also supplies the same selected,
record and constructor states to the checked client. -/
theorem ThroughBuild.client
    (run : ThroughBuild tx coins i input coin h signature key P) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    EngineWitness.KeyHash.CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i sig h signature key a s t u out method ∧
        Parsed t out method signature key fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, EngineWitness.KeyHash.Constructed b d ∧
              P d method := by
  apply (ThroughReply.client run).continueWith
  rintro _ _ _ _ ⟨s, t, u, out, method, entry, replies⟩
  refine ⟨s, t, u, out, method, entry, ?_⟩
  apply replies.continueWith
  rintro _ ⟨w, ret, y, b, d, ⟨choice, _, back, _, result, _⟩, next⟩
  exact ⟨w, ret, y, choice, b, back, d, result, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.build_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBuild.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBuild.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
