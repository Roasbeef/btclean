import BtcLean.Impl.ISA.X86.VerifySavedPairWitness

/-!
  # The selected transaction, checker and public mismatch return

  We install the transaction and checker once in the caller for
  the selected input. All reads refer to the same loaded memory as
  the flagged execution, including the installed witness header.

  Checked claims:
  * Reading the caller objects recovers the original transaction and scripts.
  * Under the block weight bound, every mismatching commitment returns false.
  * Every mismatching pair admits a path from comparison to public return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy

variable {block : BtcLean.Block} {input : TxIn} {coin : Coin} {left right : Script.Token}
  {hash : List UInt8} {tx : Tx} {i : Nat} {coins : List Coin}

/-- The flagged entry registers name two Script objects and the
linked checker. Reading them recovers the input scripts, input index,
amount and transaction body in the same loaded memory. -/
def LoadedPair (flags : Script.Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) : Prop :=
  let r := flagRegisters flags
  let m := image tx.body i coin
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let out := flagMemory m (tx.inputWitness i).isEmpty sig pk
  Loader.Entry out m sig pk (r 7) (r 6) (r 8)
    coreAMD64TransactionCheckerSlot coreAMD64CheckECDSASignatureBase
    0x831710 coreAMD64CheckECDSASignature ∧
  Loader.Reads out tx i input coin (r 7) (r 6) (r 8)

/-- A block's weight bound and two push bounds suffice to load the
selected transaction and both scripts for the flagged entry. -/
theorem loadedPair_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) : LoadedPair flags tx i input coin := by
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  have entry := flagMemory.entry (image tx.body i coin) (tx.inputWitness i).isEmpty
    flags (seq.pairLength.trans (by decide)) small
  exact ⟨entry, entry.reads (Spend.TxLimits.of_weight weight member) selected⟩

/-- A mismatching hash rejects the selected input in Script and at
the public return of every admitted invocation on its loaded caller. -/
theorem rejectCommitment_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 right.data ≠ hash) :
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      RejectsCommitment (image tx.body i coin) (tx.inputWitness i).isEmpty flags
        input.scriptSig.code.val coin.output.scriptPubKey.code.val hash left.data right.data
        (Script.scriptCheck flags coins i tx) :=
  ⟨loadedPair_of_weight flags weight member selected seq pk size,
    rejectCommitment (image tx.body i coin) flags ordered selected spent seq pk size wrong⟩

/-- The caller is loaded, Script rejects and a comparison path reaches
the public return with restored registers and status 11. The link to
the entry memory is in `rejectCommitment_of_weight`. -/
theorem existsRejectedCommitment_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 right.data ≠ hash) :
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ∃ ptr address s target u done,
        MismatchReturn flags hash left.data right.data ptr address s target u done false ∧
        done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
        done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 11 := by
  obtain ⟨loaded, reject, path⟩ :=
    rejectCommitment_of_weight flags weight member ordered selected spent seq pk size wrong
  rw [reject] at path
  exact ⟨loaded, reject, path.witness⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
