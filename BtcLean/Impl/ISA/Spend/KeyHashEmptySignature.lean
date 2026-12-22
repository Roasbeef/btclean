import BtcLean.Impl.ISA.Spend.EmptySignaturePush
import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # Script rejection of a key-hash spend with an OP_0 signature

  The empty signature passes the encoding rule for all consensus flags.
  A matching key reaches CHECKSIG with no method byte. A mismatched key
  fails at EQUALVERIFY. Neither result depends on the input witness.

  Checked claims:
  * The independent evaluator gives the exact failure selected by HASH160.
  * The selected scriptCheck result is false for every flag record.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

set_option maxRecDepth 65536

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {key : Token} {sig hash : List UInt8}

/-- The key hash determines whether evaluation ends with a false
stack top or the earlier equality error. -/
theorem verifyScript_keyHashEmptySignature (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (push : EmptySignaturePush sig key)
    (size : hash.length = 20) :
    verifyScript flags ctx sig (payToPubKeyHashScript hash) witness =
      if Hash160.hash160 key.data = hash then .error .evalFalse
      else .error (.script .equalVerify) := by
  unfold verifyScript verifyLegacyStacks
  rw [push.eval]
  dsimp only
  by_cases same : Hash160.hash160 key.data = hash
  · rw [ite_eq_left same]
    have allowed : checkSignatureEncoding flags [] = .ok () := by simp [checkSignatureEncoding]
    have code : payToPubKeyHashScript hash = payToWitnessKeyHashScript hash := rfl
    rw [code, eval_keyHashScript (by decide) _ [] size same (by simp) allowed]
    rfl
  rw [ite_eq_right same, eval_keyHashReject flags _ size same]
  rfl

/-- With the selected coin and key-hash template, the OP_0 signature
always rejects, regardless of the key or witness. -/
theorem scriptCheck_keyHashEmptySignature (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, pk, verifyScript_keyHashEmptySignature
    flags _ _ push size]
  split <;> rfl

end BtcLean.Impl.ISA.Spend
