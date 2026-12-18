import SailExecuteKeyVerifyReject

/-!
  # The paired EQUALVERIFY result at Step

  Retain the two returned words and the entire message in the
  mismatch case. Select both outcomes by the measured digest.

  Checked claims:
  * The original signature and public key survive either result
    for each choice of hash and error scratch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence ErrorAt)
open EngineWitness.KeyHash (verifierMemory VerifiedEqual)
open Tokenizer (stringBytes)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin}

/-- For the selected transaction all five scratch choices lead
through the actual verifier and dispatcher to the continuation. -/
def ThroughVerify (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig h
  ThroughBoolean tx coins i input coin h signature key fun v s out u =>
    ∀ left right, VerifyFlow left right h key u fun y =>
      VerifiedEqual m sig h signature key v s out u y left right ∧
      ∃ result, DispatcherExit y result ∧ next y result

/-- For every admitted response the paired client reaches Step
with a nil interface on equality and the actual error on mismatch. -/
theorem verify_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughVerify tx coins i input coin h signature key fun _ result =>
      result.pc = btcdRV64EngineStepBase + 214 ∧
      if Hash160.hash160 key.data = h then result.regs 10 = 0 ∧ result.regs 11 = 0
      else result.regs 10 = btcdRV64ErrorITabBase ∧ result.regs 11 = EngineWitness.window 5 ∧
        ErrorAt result.mem (result.regs 11) 21 (EngineWitness.window 6) 21 ∧
        stringBytes result.mem (EngineWitness.window 6) 21 = VerifyMessage.bytes := by
  have prior := boolean_of_weight weight member selected spent unlock pk size
  have lock := prior.locking (Spend.TxLimits.of_weight weight member) unlock size
  apply prior.extend
  intro z v t s out u path _ done _ left right
  obtain ⟨_, _, _, _, _, _, _, _, _, call⟩ := path.call
  apply (done.returned left right).extend
  intro y _ checked
  obtain ⟨result, exit⟩ := lock.dispatchExit checked call
  exact ⟨checked, result, exit, exit.1.2.1, exit.1.value checked.result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.verify_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
