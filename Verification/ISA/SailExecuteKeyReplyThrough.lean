import SailExecuteKeyReplyView
import SailExecuteKeyReplyResume

/-!
  # Both parser services and the paired return

  Use the verified initial data image to retain the original
  error strings. No premise fixes a parser outcome or the
  last byte of the signature.

  Checked claims:
  * Every matched weighted input has a paired return under the
    original service choices.
  * The corresponding checked client reaches the same state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory KeyParserEntry Parsed ParseReturned
  verifierDataInstalled)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P Q : State → State → State → UInt8 → Prop}

/-- The checked continuation after both replies starts at the
actual value parser RET, or at the sole key-failure RET. -/
def ThroughReply (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → State → UInt8 → Prop) : Prop :=
  ThroughParse tx coins i input coin h signature key fun t out method =>
    ParserReplies t out method signature key fun y =>
      ∃ z, ParserReturn t y z method signature key ∧ next t y z method

/-- On a matched spend the paired value parser returns with the
two original pushes, the signature's signing method and the
corresponding error interface for every admitted response. -/
theorem reply_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughReply tx coins i input coin h signature key fun _ _ z method =>
      ReplyView z tx.body i signature key method := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bounds := Spend.TxLimits.of_weight weight member
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have loaded := verifierDataInstalled valid fit unlock size input
  apply (parse_of_weight weight member selected spent unlock pk size same).extend
  intro result a s t u out method caller ops path _
  apply path.replies.extend
  intro y start _
  obtain ⟨z, ret⟩ := parserReturn start path.entry.encoding.parser loaded
  exact ⟨z, ret, path.returned ret bounds selected unlock size⟩

/-- Each caller and paired service combination is available for
further verification on the very next client instruction. -/
theorem ThroughReply.extend
    (run : ThroughReply tx coins i input coin h signature key P)
    (step : ∀ result a s t u out method y z,
      CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a s →
      ParsePath tx i input h signature key a s t u out method →
      ParserReturn t y z method signature key → P t y z method → Q t y z method) :
    ThroughReply tx coins i input coin h signature key Q := by
  apply ThroughParse.extend run
  intro result a s t u out method caller ops path replies
  apply replies.extend
  rintro y _ ⟨z, ret, next⟩
  exact ⟨z, ret, step result a s t u out method y z caller ops path ret next⟩

/-- The ordinary checked parser receives the same concrete return
state and continuation as the paired path. -/
theorem ThroughReply.client
    (run : ThroughReply tx coins i input coin h signature key P) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    EngineWitness.KeyHash.CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i sig h signature key a s t u out method ∧
        Parsed t out method signature key fun y =>
          ∃ z, ParseReturned t y z method signature key ∧ P t y z method := by
  apply (ThroughParse.client run).continueWith
  rintro _ _ _ _ ⟨s, t, u, out, method, call, replies⟩
  refine ⟨s, t, u, out, method, call, ?_⟩
  apply replies.client.continueWith
  rintro _ ⟨z, ret, next⟩
  exact ⟨z, ret.1, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.reply_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughReply.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughReply.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
