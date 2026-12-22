import BtcLean.Impl.ISA.X86.VerifyNullVerifyPath

/-!
  # The reached OP_0 invocation after comparison

  This witness retains the comparison path while sharing the same helper or failure state.

  Checked claims:
  * The matching branch enters the signature helper with OP_0 and the original key.
  * The mismatching branch returns to the verifier with status eleven.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory)

/-- One comparison execution reaches the helper with the original flags
or returns EQUALVERIFY failure to the original public caller. -/
theorem existsNullVerifiedCommitment {input : TxIn} {coin : Coin} {right : Script.Token}
    {hash : List UInt8} (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ s target u done, ReachedNullComparison flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data s target u ∧
      NullConsumed flags hash right.data s target u done ∧
      NullAfterEqual flags hash right.data s done := by
  intro supplied
  obtain ⟨s, target, u, reached, done, consumed, after⟩ :=
    (verifyNullCommitment m empty flags seq pk size).reached
  exact ⟨s, target, u, done, reached, consumed, after⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
