import BtcLean.Impl.ISA.Spend.AnswerVerdict

/-!
  # P2PK, P2PKH and their P2SH forms

  Each theorem reads the selected input and coin and reduces `scriptCheck`
  to one signature answer. The unlocking script is any sequence of data
  pushes of 0 to 520 bytes, with its original push opcodes.

  Checked claims:
  * A P2PK spend passes exactly if its signature answer is true and no
    witness is unexpected. The key may have any length from 0 to 520.
  * A P2PKH spend adds the key's hash comparison. This covers the earlier
    nonempty-key and empty-key rules in one statement.
  * Wrapping either script in P2SH adds the redeem script's hash. The
    signature commits to the redeem script. Without the P2SH rule only the
    hash matters.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key redeem : Token} {tokens : List Token} {hash inner : List UInt8}
  {items : List (List UInt8)} {answer : Except ScriptError Bool}

/-- The spend that `scriptCheck` builds for input `i`: the outputs of all the
coins, the index and the transaction. -/
abbrev inputSpend (coins : List Coin) (i : Nat) (tx : Tx) : SpendContext :=
  ⟨coins.map Coin.output, i, tx⟩

/-! ## Any script with an answer -/

/-- A bare output with a known answer passes exactly if the answer is true
and no witness is unexpected, when the unlocking script pushes the operands. -/
theorem scriptCheck_answer (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val tokens)
    (fits : input.scriptSig.code.val.length ≤ 10000) (count : tokens.length ≤ 1000)
    (operands : (tokens.map Token.data).reverse = items)
    (ask : Answers flags (inputSpend coins i tx) .base coin.output.scriptPubKey.code.val items
      answer)
    (plain : witnessProgram? coin.output.scriptPubKey.code.val = none ∧
      isPayToScriptHash coin.output.scriptPubKey.code.val = false) :
    scriptCheck flags coins i tx =
      (passes answer && (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have first := unlock.eval_of_fits flags ((inputSpend coins i tx).signatureChecker none none)
    fits count
  rw [operands, ← List.append_nil items] at first
  rw [scriptCheck_eq flags ordered selected spent,
    verifyScript_answer ask first (by simp) plain, spendVerdict_bind, spendVerdict_answer,
    spendVerdict_unused]

/-- A P2SH output passes exactly if the last push has the committed hash, the
redeem script's answer is true when P2SH is active, and no witness is
unexpected. -/
theorem scriptCheck_scriptHashAnswer (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val (tokens ++ [redeem]))
    (fits : input.scriptSig.code.val.length ≤ 10000) (count : tokens.length ≤ 900)
    (operands : (tokens.map Token.data).reverse = items)
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20)
    (ask : Answers flags (inputSpend coins i tx) .base redeem.data items answer)
    (plain : witnessProgram? redeem.data = none) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && (!flags.p2sh || passes answer) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have first := unlock.eval_of_fits flags ((inputSpend coins i tx).signatureChecker none none)
    fits (by simp; omega)
  have short : items.length ≤ 900 := by rw [← operands]; simpa using count
  rw [List.map_append, List.reverse_append, operands] at first
  simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.singleton_append] at first
  rw [← List.append_nil items] at first
  rw [scriptCheck_eq flags ordered selected spent, pk,
    verifyScript_scriptHashAnswer ask first unlock.pushOnly (by simpa using short) plain size]
  by_cases same : Hash160.hash160 redeem.data = hash
  swap
  · rw [ite_eq_right same, decide_eq_false same]
    rfl
  rw [ite_eq_left same, decide_eq_true same, spendVerdict_bind, spendVerdict_unused]
  cases flags.p2sh
  · rfl
  rw [ite_eq_left rfl, spendVerdict_answer]
  rfl

/-! ## One key -/

/-- One data push spends a P2PK output exactly if its signature answer under
the output's key is true and no witness is unexpected. The script code is the
whole output script. -/
theorem scriptCheck_pubKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key) :
    scriptCheck flags coins i tx =
      (passes (checkSigAnswer flags (inputSpend coins i tx) .base
          coin.output.scriptPubKey.code.val signature.data key.data) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_answer flags ordered selected spent unlock (unlock.fits (by simp))
    (by simp) rfl
    (lock.answers (by decide)) lock.noTemplates

/-- A signature and a P2PK redeem script spend a P2SH output exactly if the
redeem script has the committed hash, its signature answer is true when P2SH
is active, and no witness is unexpected. The script code is the redeem
script. -/
theorem scriptCheck_scriptHashPubKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [signature, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : KeyScript redeem.data key) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        (!flags.p2sh || passes (checkSigAnswer flags (inputSpend coins i tx) .base redeem.data
          signature.data key.data)) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_scriptHashAnswer (tokens := [signature]) flags ordered selected spent unlock
    (unlock.fits (by simp)) (by simp) rfl pk size (lock.answers (by decide)) lock.noTemplates.1

/-! ## A key hash -/

/-- Two data pushes spend a P2PKH output exactly if the key-hash answer is
true and no witness is unexpected. Either push may be empty. -/
theorem scriptCheck_keyHashAnswer (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck flags coins i tx =
      (passes (keyHashAnswer flags (inputSpend coins i tx) .base hash signature.data key.data) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_answer flags ordered selected spent unlock (unlock.fits (by simp))
    (by simp) rfl
    (by rw [pk]; exact keyHash_answers size (by decide))
    (by rw [pk]; exact keyHash_noTemplates size)

/-- A signature, a key and a P2PKH redeem script spend a P2SH output exactly
if the redeem script has the committed hash, the inner key-hash answer is
true when P2SH is active, and no witness is unexpected. -/
theorem scriptCheck_scriptHashKeyHash (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [signature, key, redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : redeem.data = payToPubKeyHashScript inner)
    (width : inner.length = 20) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        (!flags.p2sh || passes (keyHashAnswer flags (inputSpend coins i tx) .base inner
          signature.data key.data)) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_scriptHashAnswer (tokens := [signature, key]) flags ordered selected spent unlock
    (unlock.fits (by simp)) (by simp) rfl pk size
    (by rw [lock]; exact keyHash_answers width (by decide))
    (by rw [lock]; exact (keyHash_noTemplates width).1)

end BtcLean.Impl.ISA.Spend
