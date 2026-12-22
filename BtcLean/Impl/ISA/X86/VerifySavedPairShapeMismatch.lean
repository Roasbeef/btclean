import BtcLean.Impl.ISA.X86.VerifySavedPairWeight
import BtcLean.Impl.ISA.X86.VerifySavedPairReached

/-!
  # The full comparison prefix for a mismatching commitment

  Retain the actual comparison shared with the normal checker
  path and instantiate the caller with the selected transaction.

  Checked claims:
  * A different key hash returns status eleven at the public site.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)

variable {hash : List UInt8}

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- For a different key hash the same installed caller reaches the
mismatch branch before its checked false return with status eleven. -/
theorem existsReachedCommitment_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 right.data ≠ hash) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ∃ ptr address s target u done,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        MismatchReturn flags hash left.data right.data ptr address s target u done false ∧
        done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
        done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 11 := by
  intro supplied
  obtain ⟨loaded, reject, path⟩ :=
    rejectCommitment_of_weight flags weight member ordered selected spent seq pk size wrong
  rw [reject] at path
  exact ⟨loaded, reject, path.reached⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
