import BtcLean.Impl.ISA.Spend.KeyHashEncodingError

/-!
  # Consensus flags on a two-push P2PKH spend

  The signature encoding test and witness rule act at different
  times. The locking template excludes both witness-program and
  redeem-script dispatch. The statement concerns the independent
  Script rules for the same input and coins.

  Checked claims:
  * The clear-flags verdict, DERSIG and the witness test determine every flagged verdict.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig hash : List UInt8}

/-- The P2PKH locking template is neither a witness program nor
P2SH. On a matching key the consensus flags can reject the
encoding before verification or an unexpected witness after it. -/
theorem verifyScript_keyHashFlags (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (seq : PushSequence sig [signature, key])
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    spendVerdict (verifyScript flags ctx sig (payToPubKeyHashScript hash) witness) =
      (keyHashSignature ctx.tx ctx.index hash signature.data key.data &&
        (!flags.derSig || Der.isStrict signature.data.dropLast) &&
        (!flags.witness || witness.isEmpty)) := by
  have first : eval flags .base (ctx.signatureChecker none none) 0 sig [] =
      .ok [key.data, signature.data] :=
    eval_pushSequence flags _ seq (seq.pairLength.trans (by decide)) (by simp)
  have ne : signature.data ≠ [] :=
    List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have enc := keyHash_encoding flags ne
  have code : payToPubKeyHashScript hash = payToWitnessKeyHashScript hash := rfl
  have eq : (ctx.signatureChecker none none).checkEcdsa signature.data key.data
      (ecdsaScriptCode .base (payToWitnessKeyHashScript hash) signature.data) .base =
      keyHashSignature ctx.tx ctx.index hash signature.data key.data := by
    simp only [SpendContext.signatureChecker, SpendContext.checkEcdsa, keyHashSignature]
    cases signature.data.getLast? <;> rfl
  unfold verifyScript verifyLegacyStacks
  rw [first]
  dsimp only
  split at enc
  · rename_i bad
    rw [eval_keyHashEncodingError flags _ size same enc]
    obtain ⟨on, strict⟩ := Bool.and_eq_true _ _ |>.mp bad
    have off : Der.isStrict signature.data.dropLast = false := by simpa using strict
    simp [bind, Except.bind, spendVerdict, on, off]
  · rename_i valid
    have allowed : (!flags.derSig || Der.isStrict signature.data.dropLast) = true := by
      cases h : flags.derSig <;> cases b : Der.isStrict signature.data.dropLast <;>
        simp_all only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
          Bool.and_true, not_true_eq_false]
    rw [code, eval_keyHashScript (by decide) _ [] size same (by simp) enc, eq, allowed,
      witnessProgram?_keyHashScript, isPayToScriptHash_keyHashScript size]
    cases keyHashSignature ctx.tx ctx.index hash signature.data key.data <;>
      cases flags.witness <;> cases witness <;> simp [bind, Except.bind, spendVerdict,
        encodeBool, castToBool]

/-- For two complete nonempty unlocking pushes, the clear-flags
Script verdict and the two active consensus checks determine the
verdict for every flag record. -/
theorem scriptCheck_keyHashFlags (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck flags coins i tx =
      (scriptCheck .none coins i tx && (!flags.derSig || Der.isStrict signature.data.dropLast) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_keyHash ordered selected spent seq pk size,
    scriptCheck_eq flags ordered selected spent, pk]
  by_cases same : Hash160.hash160 key.data = hash
  · rw [decide_eq_true same, Bool.true_and, verifyScript_keyHashFlags flags _ _ seq size same]
  rw [decide_eq_false same, Bool.false_and, verifyScript_keyHashReject flags _ _ seq size same]
  rfl

/-- An input rejected with all flags clear remains rejected under
any combination of the consensus rules for this template. -/
theorem scriptCheck_keyHashFlags_reject (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (rejected : scriptCheck .none coins i tx = false) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_keyHashFlags flags ordered selected spent seq pk size, rejected]
  rfl

/-- With a strict signature body and an empty witness the two
optional checks cannot change the independent Script verdict. -/
theorem scriptCheck_keyHashFlags_strict (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (strict : Der.isStrict signature.data.dropLast = true)
    (empty : tx.inputWitness i = []) :
    scriptCheck flags coins i tx = scriptCheck .none coins i tx := by
  rw [scriptCheck_keyHashFlags flags ordered selected spent seq pk size, strict, empty]
  simp

/-- Any unexpected witness forces a false verdict when witness
checking is enabled on a P2PKH input. -/
theorem scriptCheck_keyHashFlags_unexpected (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (on : flags.witness = true) (unexpected : tx.inputWitness i ≠ []) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_keyHashFlags flags ordered selected spent seq pk size, on]
  simp [unexpected]

end BtcLean.Impl.ISA.Spend
