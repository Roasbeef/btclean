import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # The legacy P2PKH verdict for any two unlocking pushes

  A hash match reaches one signature check. Its last byte selects the
  legacy hash type. The script code still uses FindAndDelete, including
  the case where the signature equals the twenty-byte commitment.

  Checked claims:
  * With clear flags and a matching key the verdict equals the selected ECDSA check.
  * Without a match the same formula rejects before examining the signature.
  * A signed digest verifies. Invalid SEC1 or unparsable DER bytes reject.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig hash : List UInt8}

/-- The legacy check for the signature bytes after a successful
comparison. The final hash-type byte is excluded from DER parsing. -/
def keyHashSignature (tx : Tx) (i : Nat) (hash signature key : List UInt8) : Bool :=
  match signature.getLast? with
  | none => false
  | some hashType =>
    let code := findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)
    Ecdsa.verifyEncoded false key signature.dropLast
      (Sighash.legacy code tx i hashType.toUInt32).bytes

/-- For a matching key, two legal nonempty pushes under clear flags
return exactly the result of checking the selected signature and key. -/
theorem verifyScript_keyHashMatch (ctx : SpendContext) (witness : List (List UInt8))
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) :
    spendVerdict (verifyScript .none ctx sig (payToPubKeyHashScript hash) witness) =
      keyHashSignature ctx.tx ctx.index hash signature.data key.data := by
  have first : eval .none .base (ctx.signatureChecker none none) 0 sig [] =
      .ok [key.data, signature.data] :=
    eval_pushSequence .none _ unlock (unlock.pairLength.trans (by decide)) (by simp)
  have code : payToPubKeyHashScript hash = payToWitnessKeyHashScript hash := rfl
  have enc : checkSignatureEncoding .none signature.data = .ok () := rfl
  have eq : (ctx.signatureChecker none none).checkEcdsa signature.data key.data
      (ecdsaScriptCode .base (payToWitnessKeyHashScript hash) signature.data) .base =
      keyHashSignature ctx.tx ctx.index hash signature.data key.data := by
    simp only [SpendContext.signatureChecker, SpendContext.checkEcdsa, keyHashSignature]
    cases signature.data.getLast? <;> rfl
  rw [code, verifyScript_eq_verifyLegacy .none ctx (witnessProgram?_keyHashScript _)
    (isPayToScriptHash_keyHashScript size) (by intro h; contradiction)]
  unfold verifyLegacy verifyLegacyStacks
  rw [first]
  dsimp only
  rw [eval_keyHashScript (by decide) _ [] size same (by simp) enc, eq]
  cases keyHashSignature ctx.tx ctx.index hash signature.data key.data <;> rfl

/-- On the same ordered coins and selected input, scriptCheck is
the conjunction of the key-hash comparison and the legacy ECDSA check. -/
theorem scriptCheck_keyHash (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck .none coins i tx = (decide (Hash160.hash160 key.data = hash) &&
      keyHashSignature tx i hash signature.data key.data) := by
  by_cases same : Hash160.hash160 key.data = hash
  · rw [decide_eq_true same, Bool.true_and, scriptCheck_eq .none ordered selected spent, locking]
    exact verifyScript_keyHashMatch _ _ unlock size same
  rw [decide_eq_false same, Bool.false_and]
  exact scriptCheck_keyHashReject ordered selected spent rfl locking unlock size same

/-- The independently specified signature check fails for a key
that does not parse or for a signature body that cannot be decoded. -/
theorem keyHashSignature_invalid {sig pub : List UInt8}
    (invalid : parseSec1 pub = none ∨ Der.parseLax sig.dropLast = none) :
    keyHashSignature tx i hash sig pub = false := by
  unfold keyHashSignature
  cases sig.getLast? with
  | none => rfl
  | some hashType =>
    simp only [Ecdsa.verifyEncoded]
    rcases invalid with key | body
    · simp [key]
    cases parseSec1 pub <;> simp [body]

/-- An ECDSA signature of the actual legacy digest gives a true
check, including when FindAndDelete changes the script code. -/
theorem keyHashSignature_signed {pub : List UInt8} {hashType : UInt8} {d k r s : Nat}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (key : parseSec1 pub = some (Point.smul d Point.generator))
    (signed : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      (findAndDelete (payToPubKeyHashScript hash) (pushEncoding (Der.encode r s ++ [hashType])))
      tx i hashType.toUInt32).bytes) = some (r, s)) :
    keyHashSignature tx i hash (Der.encode r s ++ [hashType]) pub = true := by
  simp only [keyHashSignature, List.getLast?_concat, List.dropLast_concat]
  exact Ecdsa.verifyEncoded_encode_sign_of_parseSec1 hk0 hkn
    (Sighash.legacy _ tx i hashType.toUInt32).2 signed key

end BtcLean.Impl.ISA.Spend
