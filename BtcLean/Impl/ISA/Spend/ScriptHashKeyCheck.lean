import BtcLean.Impl.ISA.Spend.LegacyRules

/-!
  # The rule for a P2SH spend of a one-key or key-hash redeem script

  Checked claims:
  * With the P2SH rule on, the spend passes exactly if the last push has the
    committed hash, the signature before it is right for the redeem script and
    no witness is unexpected. Other pushes may come first.
  * The same holds for a key-hash redeem script, with the answer for the
    signature and the key.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes hash inner : List UInt8} {prior tokens : List Token} {sig redeem key : Token}
  {items : List (List UInt8)} {answer : Except ScriptError Bool}

/-- P2SH around any script with a known answer for the pushes `tokens`. The
pushes `prior` come first and stay below. -/
theorem scriptCheck_scriptHashPrior (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (active : flags.p2sh = true) (size : hash.length = 20)
    (unlock : PushSequence bytes (prior ++ (tokens ++ [redeem])))
    (operands : (tokens.map Token.data).reverse = items)
    (small : bytes.length ≤ 10000) (room : prior.length + tokens.length ≤ 900)
    (ask : Answers flags ⟨coins.map Coin.output, i, tx⟩ .base redeem.data items answer)
    (plain : witnessProgram? redeem.data = none) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && passes answer &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have first := eval_pushSequence flags
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) unlock small
    (by simp; omega)
  rw [scriptCheck_eq flags ordered selected spent, left, right,
    verifyScript_scriptHashAnswer (rest := (prior.map Token.data).reverse) ask
      (by simpa [← operands] using first) unlock.dataPushes.pushOnly
      (by simp [← operands]; omega) plain size]
  by_cases same : Hash160.hash160 redeem.data = hash
  · rw [ite_eq_left same, ite_eq_left active, decide_eq_true same, spendVerdict_bind,
      spendVerdict_answer, spendVerdict_unused, Bool.true_and]
  · rw [ite_eq_right same, decide_eq_false same]
    rfl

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
          key.data) && (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_scriptHashPrior (tokens := [sig]) ordered selected spent left right active size unlock
    rfl small (by simp only [List.length_singleton]; omega) (lock.answers (by decide))
    lock.noTemplates.1

/-- P2SH around a key-hash script. -/
theorem scriptCheck_scriptHashKeyHashPrior (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (active : flags.p2sh = true) (size : hash.length = 20)
    (unlock : PushSequence bytes (prior ++ [sig, key, redeem]))
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20)
    (small : bytes.length ≤ 10000) (room : prior.length ≤ 898) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        passes (keyHashAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base inner sig.data key.data) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_scriptHashPrior (tokens := [sig, key]) ordered selected spent left right active size
    unlock rfl small (by simp only [List.length_cons, List.length_nil]; omega)
    (by rw [lock]; exact keyHash_answers width (by decide))
    (by rw [lock]; exact (keyHash_noTemplates width).1)

end BtcLean.Impl.ISA.Spend
