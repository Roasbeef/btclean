import SailExecuteKeyIssueReplies

/-!
  # The actual classifier result for each failed parse

  Keep the successful method invocation unchanged and continue
  both failed parser branches to the common false result test.

  Checked claims:
  * Each matching input reaches the verifier or the paired
      error handling path with its negative result.
  * The checked classifier consumes the same service responses.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory KeyParserEntry Parsed ParseReturned VerifierSelected
  VerifierRecord Routed ClassifiedThrough)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P Q : State → Prop}

/-- A complete parse retains the copied verifier at its entry.
A failure reaches the negative result after both service calls. -/
def ThroughIssue (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (next : State → Prop) : Prop :=
  ThroughRoute tx coins i input coin h signature key fun z r method =>
    RouteView z r tx.body i h signature key method ∧
      (z.regs 13 ≠ 0 → Issues signature z r next)

/-- The paired handler sees zero on either failed-parse arm for
every admitted allocation and classification response. -/
theorem issue_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughIssue tx coins i input coin h signature key (fun e => e.regs 10 = 0) := by
  have bounds := Spend.TxLimits.of_weight weight member
  apply (route_of_weight weight member selected spent unlock pk size same).extend
  intro result a s t u out method v w y b d z r caller ops path ret built route view
  exact ⟨view, route.issues built ret path bounds selected unlock size⟩

/-- Continue on the failed arm with all the original states
and both subsequent service responses. -/
theorem ThroughIssue.extend
    (run : ThroughIssue tx coins i input coin h signature key P)
    (step : ∀ result a s t u out method v w y b d z r,
      CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a s →
      ParsePath tx i input h signature key a s t u out method →
      ParserReturn t v w method signature key →
      BuildPath t w y b d → RoutePath signature d z r →
      ∀ {scratch temp j q p e}, IssuePath signature z r scratch temp j q p e →
        P e → Q e) :
    ThroughIssue tx coins i input coin h signature key Q := by
  apply ThroughRoute.extend run
  rintro result a s t u out method v w y b d z r caller ops path ret built route ⟨view, issue⟩
  refine ⟨view, fun bad => (issue bad).extend ?_⟩
  intro scratch temp j q p e trace next
  exact step result a s t u out method v w y b d z r caller ops path ret built route trace next

/-- The checked client and its classification continuation use the
same reached parser, receiver, service replies and result state. -/
theorem ThroughIssue.client
    (run : ThroughIssue tx coins i input coin h signature key P) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    EngineWitness.KeyHash.CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i sig h signature key a s t u out method ∧
        Parsed t out method signature key fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, EngineWitness.KeyHash.Constructed b d ∧
              ∃ z, EngineWitness.KeyHash.Copied signature d z ∧
                ∃ r, Routed z r ∧ ClassifiedThrough signature key z r P := by
  apply (ThroughRoute.client run).continueWith
  rintro _ _ _ _ ⟨s, t, u, out, method, entry, replies⟩
  refine ⟨s, t, u, out, method, entry, ?_⟩
  apply replies.continueWith
  rintro _ ⟨w, ret, y, choice, b, back, d, output, z, copy, r, call, view, cases⟩
  exact ⟨w, ret, y, choice, b, back, d, output, z, copy, r, call, view.classified cases⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.issue_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughIssue.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughIssue.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
