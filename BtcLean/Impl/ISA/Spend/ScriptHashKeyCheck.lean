import BtcLean.Impl.ISA.Spend.LegacyRules

/-!
  # The rule for a P2SH spend of a one-key redeem script

  Checked claims:
  * With the P2SH rule on, the spend passes exactly if the last push has the
    committed hash, the signature before it is right for the redeem script and
    no witness is unexpected. Other pushes may come first.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes hash : List UInt8} {prior : List Token} {sig redeem key : Token}

/-- P2SH around `<key> OP_CHECKSIG`. -/
theorem scriptCheck_scriptHashKey (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (active : flags.p2sh = true) (size : hash.length = 20)
    (unlock : PushSequence bytes (prior ++ [sig, redeem])) (lock : KeyScript redeem.data key)
    (small : bytes.length ≤ 10000) (room : prior.length ≤ 899) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        passes (checkSigAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base redeem.data sig.data
          key.data) && (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have first := eval_pushSequence flags
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) unlock small
    (by simp; omega)
  rw [scriptCheck_eq flags ordered selected spent, left, right,
    verifyScript_scriptHashAnswer (rest := (prior.map Token.data).reverse)
      (lock.answers (by decide)) (by simpa using first) unlock.dataPushes.pushOnly
      (by simp; omega) lock.noTemplates.1 size]
  by_cases same : Hash160.hash160 redeem.data = hash
  · rw [ite_eq_left same, ite_eq_left active, decide_eq_true same, spendVerdict_bind,
      spendVerdict_answer, spendVerdict_unused, Bool.true_and]
  · rw [ite_eq_right same, decide_eq_false same]
    rfl

end BtcLean.Impl.ISA.Spend
