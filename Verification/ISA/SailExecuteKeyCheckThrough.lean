import SailExecuteKeyCheckView

/-!
  # Every matching comparison enters CHECKSIG

  Require only the same two pushes and their matching commitment.
  Carry the independent choices from the hash calls and from
  verification through the concrete handler entry.

  Checked claims:
  * The reached inputs at opcodeCheckSig are the selected input's
    original signature and public key.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin}

/-- Every comparison response reaches the final opcode on a
matched commitment with the same selected transaction. -/
def ThroughCheck (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (next : State → Prop) : Prop :=
  ThroughVerify tx coins i input coin h signature key fun _ result =>
    ∃ a, CheckPath tx i input h signature key result a ∧ next a

/-- Every earlier response reaches a CHECKSIG entry that reads the
actual selected signature and key through both stack pointers. -/
theorem check_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughCheck tx coins i input coin h signature key
      fun a => CheckView a tx.body i signature key := by
  have run := verify_of_weight weight member selected spent unlock pk size
  have bounds := Spend.TxLimits.of_weight weight member
  have lock := ThroughBoolean.locking run bounds unlock size
  apply run.extend
  intro z v s out u left right y result path _ done exit _
  obtain ⟨a, entry⟩ := path.check lock done exit bounds selected unlock size same
  exact ⟨a, entry, entry.reads unlock⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.check_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
