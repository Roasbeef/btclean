import SailExecuteKeyIssueWitness
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # The paired failed-parse value and independent Script rule

  A failed key or signature parse suffices for the independent
  clear-flags rejection rule. The handler separately reaches
  zero at its result test.

  Checked claims:
  * Every failed parser branch reaches the independent false
      value at the handler before returning to the dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token}

/-- Every admitted result and the actual witness under each scratch
assignment agree with the independent failed-parse verdict. -/
def IssueAgreement (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) : Prop :=
  let ok := Script.scriptCheck .none coins i tx
  ok = false ∧
  ThroughIssue tx coins i input coin h signature key (fun e => e.regs 10 = if ok then 1 else 0) ∧
  ∀ first second third left right keyScratch sigScratch scratch temp,
    ∃ method e, IssueRun tx coins i input coin h signature key
        first second third left right keyScratch sigScratch scratch temp method e ∧
      signature.data.getLast? = some method ∧ IssueWords signature e ∧
      e.regs 10 = (if ok then 1 else 0)

/-- A failed parse on a matching weighted spend yields the independent
clear-flags rejection bit at the paired CHECKSIG result test. -/
theorem issueAgreement_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    IssueAgreement tx coins i input coin h signature key := by
  have rule := Spend.scriptCheck_failedParse ordered selected spent unlock pk size failed
  have run := issue_of_weight weight member selected spent unlock pk size same
  unfold IssueAgreement
  dsimp only
  rw [rule]
  exact ⟨rfl, run, run.witness failed⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.issueAgreement_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
