import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The Script rule for a key script after any data pushes

  Checked claims:
  * The spend passes exactly if the signature check of the last pushed item
    passes and the witness rule accepts.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes pk : List UInt8} {prior : List Token} {sig key : Token}

/-- A key script spent with data pushes passes exactly if the last item is a
valid signature under the key. Items below it do not matter. -/
theorem scriptCheck_keyScript (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes) (right : coin.output.scriptPubKey.code.val = pk)
    (unlock : PushSequence bytes (prior ++ [sig])) (lock : KeyScript pk key)
    (small : bytes.length ≤ 10000) (room : prior.length ≤ 900) :
    scriptCheck flags coins i tx =
      (passes (checkSigAnswer flags ⟨coins.map Coin.output, i, tx⟩ .base pk sig.data key.data) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have first := eval_pushSequence flags
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) unlock small
    (by simp; omega)
  rw [scriptCheck_eq flags ordered selected spent, left, right,
    verifyScript_answer (rest := (prior.map Token.data).reverse) (lock.answers (by decide))
      (by simpa using first) (by simpa using room) lock.noTemplates,
    spendVerdict_bind, spendVerdict_answer, spendVerdict_unused]

end BtcLean.Impl.ISA.Spend
