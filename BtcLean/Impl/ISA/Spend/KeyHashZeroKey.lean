import BtcLean.Impl.ISA.Spend.ZeroKeyPair
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # Independent P2PKH verdict with an empty public key

  EQUALVERIFY runs before the signature encoding test. Even if the
  commitment matches the empty byte vector and the signature encoding
  is permitted, an empty public key cannot pass the SEC1 parser.

  Checked claims:
  * The hash comparison and encoding check determine the exact error.
  * The selected input fails for every signature, witness and flag set.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {op : UInt8} {signature : Token} {sig hash : List UInt8}

/-- A mismatching empty key fails at EQUALVERIFY. A matching one fails
at the signature encoding check or leaves a false stack top. -/
theorem verifyScript_keyHashZeroKey (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (push : ZeroKeyPush sig signature op)
    (size : hash.length = 20) :
    verifyScript flags ctx sig (payToPubKeyHashScript hash) witness =
      if Hash160.hash160 [] = hash then
        if flags.derSig && !signature.data.isEmpty && !isValidSignatureEncoding signature.data
        then .error (.script .sigDer) else .error .evalFalse
      else .error (.script .equalVerify) := by
  unfold verifyScript verifyLegacyStacks
  rw [push.eval]
  dsimp only
  by_cases same : Hash160.hash160 [] = hash
  · rw [ite_eq_left same]
    by_cases bad : (flags.derSig && !signature.data.isEmpty &&
        !isValidSignatureEncoding signature.data) = true
    · rw [ite_eq_left bad]
      have enc : checkSignatureEncoding flags signature.data = .error .sigDer := by
        rw [checkSignatureEncoding, ite_eq_left bad]
      rw [eval_keyHashEncodingError flags _ size same enc]
      rfl
    · rw [ite_eq_right bad]
      have enc : checkSignatureEncoding flags signature.data = .ok () := by
        rw [checkSignatureEncoding, ite_eq_right bad]
      have code : payToPubKeyHashScript hash = payToWitnessKeyHashScript hash := rfl
      have failed : (ctx.signatureChecker none none).checkEcdsa signature.data []
          (ecdsaScriptCode .base (payToWitnessKeyHashScript hash) signature.data) .base =
          false := by
        have h : keyHashSignature ctx.tx ctx.index hash signature.data [] = false :=
          keyHashSignature_failedParse (.inl rfl)
        rw [← h]
        simp only [SpendContext.signatureChecker, SpendContext.checkEcdsa, keyHashSignature]
        cases signature.data.getLast? <;> rfl
      rw [code, eval_keyHashScript (by decide) _ [] size same (by simp) enc, failed]
      rfl
  rw [ite_eq_right same, eval_keyHashReject flags _ size same]
  rfl

/-- For every consensus flag set, a bounded data push followed by an
empty key push fails against every 20-byte P2PKH commitment. -/
theorem scriptCheck_keyHashZeroKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, pk, verifyScript_keyHashZeroKey _ _ _ push size]
  split_ifs <;> rfl

end BtcLean.Impl.ISA.Spend
