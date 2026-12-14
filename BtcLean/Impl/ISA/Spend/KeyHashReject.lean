import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # P2PKH rejection before CHECKSIG

  Checked claims:
  * A key whose HASH160 differs from the 20-byte commitment
    fails at OP_EQUALVERIFY for every signature checker.
  * Two complete unlocking pushes reach that exact failure.
  * The selected input with that spent output fails scriptCheck.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig hash : List UInt8}

/-- A legacy key-hash script fails at OP_EQUALVERIFY on a mismatch
regardless of the signature bytes or the checker. -/
theorem eval_keyHashReject (flags : Flags) (checker : SignatureChecker)
    {pubkey signature : List UInt8} (size : hash.length = 20)
    (different : Hash160.hash160 pubkey ≠ hash) :
    eval flags .base checker 0 (payToPubKeyHashScript hash) [pubkey, signature] =
      .error .equalVerify := by
  have script : payToPubKeyHashScript hash = 118 :: 169 :: (pushEncoding hash ++ [136, 172]) := rfl
  let start := ExecState.initial [pubkey, signature] 0
  let doubled : ExecState := ⟨[pubkey, pubkey, signature], [], [], 1, 1, none, 0⟩
  let hashed : ExecState := ⟨[Hash160.hash160 pubkey, pubkey, signature], [], [], 2, 2, none, 0⟩
  have dup (program : List UInt8) :
      step ⟨flags, .base, checker, program⟩ ⟨118, []⟩ 0 start = .ok doubled := rfl
  have digest (program : List UInt8) :
      step ⟨flags, .base, checker, program⟩ ⟨169, []⟩ 0 doubled = .ok hashed := rfl
  have check : Opcode.ofByte 136 = .equal true := rfl
  simp only [eval, evalState]
  rw [ite_eq_right (by simp [keyHashLength size]), script, run_opcode (by decide) (by decide)]
  rw [dup]
  dsimp only
  rw [run_opcode (by decide) (by decide)]
  rw [digest]
  dsimp only
  rw [run_pushEncoding_append (by omega) rfl (by simp [hashed]), run_opcode (by decide) (by decide)]
  simp [step, bind, Except.bind, dispatch, countOpcode, SigVersion.isPreTapscript, check,
    Opcode.isDisabled, execute, equal, different, Except.map, hashed]

/-- Both complete unlocking pushes run before the locking script
returns the equality error. Witness data cannot change this error. -/
theorem verifyScript_keyHashReject (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (unlock : PushSequence sig [signature, key])
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    verifyScript flags ctx sig (payToPubKeyHashScript hash) witness =
      .error (.script .equalVerify) := by
  have first : eval flags .base (ctx.signatureChecker none none) 0 sig [] =
      .ok [key.data, signature.data] :=
    eval_pushSequence flags _ unlock (unlock.pairLength.trans (by decide)) (by simp)
  simp only [verifyScript, verifyLegacyStacks, first, eval_keyHashReject flags _ size different]
  rfl

/-- The coin and input selected at the same index reject under
the fixture's zero flags if the pushed key has the wrong hash. -/
theorem scriptCheck_keyHashReject (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20)
    (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false := by
  rw [scriptCheck_eq .none ordered selected spent, unlocking, locking,
    verifyScript_keyHashReject .none _ _ unlock size different]
  rfl

end BtcLean.Impl.ISA.Spend
