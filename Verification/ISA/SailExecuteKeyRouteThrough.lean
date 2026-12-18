import SailExecuteKeyRouteView

/-!
  # The selected call for every parser response

  The checked path and its paired continuation share the same
  parser, constructor and copied interface throughout.

  Checked claims:
  * Weight, membership and actual matching inputs suffice for
      the copied verifier or typed error call.
  * Both models reach the same selected invocation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory KeyParserEntry Parsed ParseReturned VerifierSelected
  VerifierRecord Routed)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P Q : State → State → UInt8 → Prop}

/-- Every admitted parser response reaches the copied interface
and the actual selected invocation. -/
def ThroughRoute (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → UInt8 → Prop) : Prop :=
  ThroughBuild tx coins i input coin h signature key fun d method =>
    ∃ z r, RoutePath signature d z r ∧ next z r method

/-- The paired handler reaches either the original verifier method
or its error allocation on the selected matching input. -/
theorem route_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughRoute tx coins i input coin h signature key fun z r method =>
      RouteView z r tx.body i h signature key method := by
  have bounds := Spend.TxLimits.of_weight weight member
  apply (build_of_weight weight member selected spent unlock pk size same).extend
  intro result a s t u out method v w y b d caller ops path ret built _
  obtain ⟨z, r, route⟩ := built.route ret path bounds selected unlock size
  exact ⟨z, r, route, route.read built ret path bounds selected unlock size⟩

/-- The continuation receives the same original parser and
constructor as well as the paired moves and selected call. -/
theorem ThroughRoute.extend
    (run : ThroughRoute tx coins i input coin h signature key P)
    (step : ∀ result a s t u out method v w y b d z r,
      CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a s →
      ParsePath tx i input h signature key a s t u out method →
      ParserReturn t v w method signature key →
      BuildPath t w y b d → RoutePath signature d z r → P z r method → Q z r method) :
    ThroughRoute tx coins i input coin h signature key Q := by
  apply ThroughBuild.extend run
  rintro result a s t u out method v w y b d caller ops path ret built ⟨z, r, route, next⟩
  exact ⟨z, r, route,
    step result a s t u out method v w y b d z r caller ops path ret built route next⟩

/-- The ordinary client receives the same two copies and selected
call after its own linked constructor return. -/
theorem ThroughRoute.client
    (run : ThroughRoute tx coins i input coin h signature key P) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    EngineWitness.KeyHash.CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i sig h signature key a s t u out method ∧
        Parsed t out method signature key fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, EngineWitness.KeyHash.Constructed b d ∧
              ∃ z, EngineWitness.KeyHash.Copied signature d z ∧
                ∃ r, Routed z r ∧ P z r method := by
  apply (ThroughBuild.client run).continueWith
  rintro _ _ _ _ ⟨s, t, u, out, method, entry, replies⟩
  refine ⟨s, t, u, out, method, entry, ?_⟩
  apply replies.continueWith
  rintro _ ⟨w, ret, y, choice, b, back, d, output, z, r, path, next⟩
  exact ⟨w, ret, y, choice, b, back, d, output, z, path.copy, r, path.call, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.route_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughRoute.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughRoute.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
