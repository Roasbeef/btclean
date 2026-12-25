import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Script.Spend.P2wpkhSpend

/-!
  # The Script rule for a P2WPKH spend

  Checked claims:
  * With the witness rule on, an empty unlocking script and a witness with two
    items, the spend passes exactly if the program is true as a stack element,
    both items have at most 520 bytes, and the key-hash answer for the witness
    is true.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
  {digest sig key : List UInt8}

/-- A P2WPKH spend with a two-item witness. -/
theorem scriptCheck_witnessKeyHash (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x14 :: digest)
    (held : tx.inputWitness i = [sig, key]) (active : flags.witness = true)
    (size : digest.length = 20) :
    scriptCheck flags coins i tx =
      (castToBool digest && decide (sig.length ≤ 520 ∧ key.length ≤ 520) &&
        passes (keyHashAnswer flags ⟨coins.map Coin.output, i, tx⟩ .witnessV0 digest sig key)) := by
  have native : witnessProgram? (0 :: 0x14 :: digest) = some (0, digest) := by
    simp [witnessProgram?, size]
  rw [scriptCheck_eq flags ordered selected spent, left, right, held,
    verifyScript_nativeProgram native (eval_keyHashProgram flags _ size), ite_eq_left active,
    verifyWitnessProgram_keyHashAnswer size]
  cases castToBool digest
  · rfl
  rw [ite_eq_left rfl, Bool.true_and]
  by_cases large : 520 < sig.length ∨ 520 < key.length
  · rw [ite_eq_left large, decide_eq_false (by omega)]
    rfl
  · rw [ite_eq_right large, decide_eq_true (by omega), Bool.true_and, spendVerdict_answer]

end BtcLean.Impl.ISA.Spend
