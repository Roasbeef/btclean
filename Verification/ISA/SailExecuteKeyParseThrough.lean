import SailExecuteKeyParseView

/-!
  # The measured public-key parser call for every matched spend

  Retain each earlier service choice and its paired client.
  The handler, argument pops and parser calls agree on one
  selected input, up to the public-key parsing request.

  Checked claims:
  * Each matched two-push input reaches the measured key request.
  * Each scratch choice supplies a witness and the original
    checked continuity theorem still applies.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory KeyParserEntry)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P Q : State → State → UInt8 → Prop}

/-- The original handler and both verifier calls remain available
at every public-key parsing request. -/
def ThroughParse (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → UInt8 → Prop) : Prop :=
  ThroughOperands tx coins i input coin h signature key fun a s =>
    ∃ t u out method, ParsePath tx i input h signature key a s t u out method ∧
      next t out method

/-- Every earlier reply reaches both encoding checks and the key
parser with the actual key, saved prefix, method and transaction. -/
theorem parse_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughParse tx coins i input coin h signature key fun _ out method =>
      ParseView out tx.body i signature key method := by
  apply (operands_of_weight weight member selected spent unlock pk size same).extend
  intro result a s caller operands _
  obtain ⟨t, u, out, method, path⟩ := operands.parseKey caller
    (Spend.TxLimits.of_weight weight member) selected unlock size
  exact ⟨t, u, out, method, path, path.reads⟩

/-- Each arbitrary scratch assignment reaches the same measured
key and prefix on the full caller path. -/
theorem ThroughParse.witness
    (run : ThroughParse tx coins i input coin h signature key P)
    (first second third left right : Memory) :
    ∃ y result a s t u out method, VerifyRun tx coins i input coin h signature key
      first second third left right y result ∧
      CheckPath tx i input h signature key result a ∧
      OperandPath tx i input h signature key a s ∧
      ParsePath tx i input h signature key a s t u out method ∧ P t out method := by
  obtain ⟨y, result, a, s, path, call, ops, t, u, out, method, parsed, next⟩ :=
    ThroughOperands.witness run first second third left right
  exact ⟨y, result, a, s, t, u, out, method, path, call, ops, parsed, next⟩

/-- The ordinary client observes the very same linked parser call
as the paired path, with the same method and continuation. -/
theorem ThroughParse.client
    (run : ThroughParse tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.CheckSigThroughIn
      (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key fun a =>
        ∃ s t u out method, KeyParserEntry
          (verifierMemory tx.body i input input.scriptSig.code.val h)
          tx.body i input.scriptSig.code.val h signature key a s t u out method ∧
          P t out method := by
  apply (ThroughOperands.client run).continueWith
  rintro _ _ _ _ ⟨s, _, t, u, out, method, path, next⟩
  exact ⟨s, t, u, out, method, path.entry, next⟩

/-- A continuation may use the original caller and all paired calls
at each admitted response before key parsing. -/
theorem ThroughParse.extend
    (run : ThroughParse tx coins i input coin h signature key P)
    (step : ∀ result a s t u out method, CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a s →
      ParsePath tx i input h signature key a s t u out method →
      P t out method → Q t out method) :
    ThroughParse tx coins i input coin h signature key Q := by
  apply ThroughOperands.extend run
  rintro result a s call ops ⟨t, u, out, method, path, next⟩
  exact ⟨t, u, out, method, path, step result a s t u out method call ops path next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parse_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughParse.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughParse.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughParse.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
