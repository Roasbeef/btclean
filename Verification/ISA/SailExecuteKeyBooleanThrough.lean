import SailExecuteKeyBooleanView
import SailExecuteKeyCompareWitness

/-!
  # The actual result at the selected verifier

  Retain the original selected transaction, comparison and pop in
  a single path for every admitted hash reply.

  Checked claims:
  * The paired decision reports the hash comparison for the
    selected input and spent coin.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory verifierInstalled verifyFieldsIn)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin}

/-- Continue the paired client from the same comparison and pop.
The verifier memory uses the selected transaction and script bytes. -/
def ThroughBoolean (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → State → State → Prop) : Prop :=
  ThroughCompare tx coins i input coin h signature key fun v _ s =>
    ∃ out u, BooleanRecord (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val h signature key v s out u ∧ next v s out u

/-- Every admitted response reaches the Boolean decision with
the published bytes and the bit for the measured key and script. -/
theorem boolean_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughBoolean tx coins i input coin h signature key
      (fun _ _ out u => BooleanView out u (if Hash160.hash160 key.data = h then 1 else 0)) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bounds := Spend.TxLimits.of_weight weight member
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  apply (compare_of_weight weight member selected spent unlock pk size).extend
  intro z v t s path result bit
  obtain ⟨_, _, _, _, _, _, _, _, _, call⟩ := path.call
  obtain ⟨out, u, done⟩ := booleanDecision result.run.result call result.code
    (EngineWitness.DigestLayout.setupIn ok).1 (verifyFieldsIn ok) result.guard
  exact ⟨out, u, done, bit ▸ done.view⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.boolean_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
