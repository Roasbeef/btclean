import BtcLean.Impl.ISA.X86.VerifySavedPairShapeReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight
import BtcLean.Impl.ISA.X86.VerifySavedPairPrefix
import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejection

/-!
  # Public false return on a failed key shape test

  The checker rejects the measured key before hashing the
  transaction. No data representation for a digest or a key is
  needed on this path.

  Checked claims:
  * All reached comparisons allow the same malformed key return.
  * One such path starts at the weighted transaction and restores the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- With a matching commitment and a passed or disabled encoding
check, every admitted comparison path for a key of unsupported
shape reaches the public false return. -/
theorem rejectShape_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (bad : ¬ Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    Script.scriptCheck .none coins i tx = false ∧ Script.scriptCheck flags coins i tx = false ∧
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ out, ShapeReturn flags hash left.data right.data ptr address
            (Core.SequencePool.headers 4) s target u out := by
  intro supplied
  have clear := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (.inl (Spend.keyParses_of_bad_shape bad))
  have rejected := Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk
    size clear
  refine ⟨clear, rejected, loadedPair_of_weight flags weight member selected seq pk size, ?_⟩
  apply (rejectMethod (image tx.body i coin) (tx.inputWitness i).isEmpty flags seq pk size
    same strict bad).extend
  intro ptr address s call res target invoked out u compare _ _ reached
  obtain ⟨_, _, _, _, _, equal⟩ := compare.prior.1
  obtain ⟨_, _, fail⟩ := reached
  obtain ⟨_, leave⟩ := fail.leave size
  obtain ⟨_, consumed⟩ := leave.consume size
  obtain ⟨_, item⟩ := consumed.limit equal size
  obtain ⟨_, result⟩ := item.exit size
  exact result.finish size

/-- A loaded two-push spend with the wrong key shape reaches the
original caller with RAX zero and status two after a matching hash
and a passed or disabled encoding check. -/
theorem existsReachedShape_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (bad : ¬ Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    Script.scriptCheck .none coins i tx = false ∧ Script.scriptCheck flags coins i tx = false ∧
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u final,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        ShapeReturn flags hash left.data right.data ptr address (Core.SequencePool.headers 4)
          s target u final ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧ final.regs 0 = 0 ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 = 2 := by
  intro supplied
  obtain ⟨clear, rejected, loaded, path⟩ :=
    rejectShape_of_weight flags weight member ordered selected spent seq pk size same strict bad
  obtain ⟨ptr, address, s, target, u, reached, final, returned⟩ := path.reached
  exact ⟨clear, rejected, loaded, ptr, address, s, target, u, final, reached, returned,
    returned.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
