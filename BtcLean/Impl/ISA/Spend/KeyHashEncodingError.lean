import BtcLean.Impl.ISA.Spend.KeyHashVerdict

/-!
  # The P2PKH encoding check under DERSIG

  The encoding rule runs after the key comparison. It tests the
  DER body before the legacy verifier sees a signature or digest.

  Checked claims:
  * A nonempty signature contributes every byte except its signing method.
  * A failed encoding check returns the DER error for every checker.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig hash : List UInt8}

/-- For a nonempty signature, DERSIG inspects exactly the bytes
before the last byte. The method does not affect this test. -/
theorem keyHash_encoding (flags : Flags) (ne : sig ≠ []) :
    checkSignatureEncoding flags sig =
      if flags.derSig && !Der.isStrict sig.dropLast then .error .sigDer else .ok () := by
  have tail := List.dropLast_append_getLast ne
  have valid : isValidSignatureEncoding sig = Der.isStrict sig.dropLast := by
    rw [isValidSignatureEncoding_eq_der, ← Der.isValidSignatureEncoding_append_singleton
      sig.dropLast (sig.getLast ne), tail]
  simp [checkSignatureEncoding, valid, ne]

/-- When the key matches but the consensus encoding check fails,
the locking program returns the DER error at CHECKSIG before
the signature checker can affect the result. -/
theorem eval_keyHashEncodingError (flags : Flags) (checker : SignatureChecker)
    {pubkey signature : List UInt8} (size : hash.length = 20)
    (same : Hash160.hash160 pubkey = hash)
    (bad : checkSignatureEncoding flags signature = .error .sigDer) :
    eval flags .base checker 0 (payToPubKeyHashScript hash) [pubkey, signature] =
      .error .sigDer := by
  have script : payToPubKeyHashScript hash = 118 :: 169 :: (pushEncoding hash ++ [136, 172]) := rfl
  let start := ExecState.initial [pubkey, signature] 0
  let doubled : ExecState := ⟨[pubkey, pubkey, signature], [], [], 1, 1, none, 0⟩
  let hashed : ExecState := ⟨[Hash160.hash160 pubkey, pubkey, signature], [], [], 2, 2, none, 0⟩
  have dup (program : List UInt8) :
      step ⟨flags, .base, checker, program⟩ ⟨118, []⟩ 0 start = .ok doubled := rfl
  have digest (program : List UInt8) :
      step ⟨flags, .base, checker, program⟩ ⟨169, []⟩ 0 doubled = .ok hashed := rfl
  have equalOp : Opcode.ofByte 136 = .equal true := rfl
  have sigOp : Opcode.ofByte 172 = .checkSig false := rfl
  simp only [eval, evalState]
  rw [ite_eq_right (by simp [keyHashLength size]), script, run_opcode (by decide) (by decide)]
  rw [dup]
  dsimp only
  rw [run_opcode (by decide) (by decide)]
  rw [digest]
  dsimp only
  rw [run_pushEncoding_append (by omega) rfl (by simp [hashed]), run_opcode (by decide) (by decide)]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, SigVersion.isPreTapscript, UInt8.reduceToNat, Nat.reduceLT, decide_true,
    Bool.and_self, Nat.reduceAdd, same, Opcode.isDisabled, equalOp, Bool.false_eq_true,
    List.all_nil, execute, equal, checkStackSize, List.length_cons, zero_add, add_zero,
    Order.lt_two_iff, Nat.not_ofNat_le_one, hashed]
  rw [run_opcode (by decide) (by decide)]
  simp [step, bind, Except.bind, dispatch, countOpcode, SigVersion.isPreTapscript, sigOp,
    Opcode.isDisabled, execute, checkSig, checkSignature, bad, Except.map]

end BtcLean.Impl.ISA.Spend
