import BtcLean.Impl.ISA.X86.VerifySavedPairDerReached
import BtcLean.Impl.ISA.X86.VerifySavedPairDerWitness
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight

/-!
  # The selected transaction and the public encoding rejection

  The loader installs the transaction, input, amount and checker.
  We keep the comparison path so the return uses the same caller
  and the same operands as the hash check.

  Checked claims:
  * Script and VerifyScript reject the same selected input.
  * The return from comparison restores the saved registers.
  * One path from the loaded caller returns zero with status 23.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy

variable {block : BtcLean.Block} {input : TxIn} {coin : Coin} {left right : Script.Token}
  {hash : List UInt8} {tx : Tx} {i : Nat} {coins : List Coin}

open BtcLean.Secp256k1

/-- On its loaded transaction and checker a matching key hash with
a malformed signature returns false on every admitted comparison
path when DERSIG is set. Script rejects the same input. -/
theorem rejectDer_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict left.data.dropLast = false) :
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      RejectsDer (image tx.body i coin) (tx.inputWitness i).isEmpty flags
        input.scriptSig.code.val coin.output.scriptPubKey.code.val hash left.data right.data
        (Script.scriptCheck flags coins i tx) :=
  ⟨loadedPair_of_weight flags weight member selected seq pk size,
    rejectDer (image tx.body i coin) flags ordered selected spent seq pk size same enabled
      malformed⟩

/-- Script rejects the loaded input. There are comparison states from
which the encoding error restores the saved registers and returns zero
with status 23. -/
theorem existsRejectedDer_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict left.data.dropLast = false) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ∃ ptr address s target u done,
        DerReturn flags hash left.data right.data ptr address s target u done false ∧
        done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
        done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 23 := by
  intro supplied
  obtain ⟨loaded, reject, path⟩ :=
    rejectDer_of_weight flags weight member ordered selected spent seq pk size same enabled
      malformed
  rw [reject] at path
  exact ⟨loaded, reject, path.witness⟩

/-- With a matching P2PKH hash, DERSIG set and a malformed signature,
Script rejects the selected input. One execution from the loaded caller
reaches the comparison, restores the saved registers and thread base,
and returns zero at 0x5000 with status 23. -/
theorem existsReachedDer_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict left.data.dropLast = false) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ∃ ptr address s target u done,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        DerReturn flags hash left.data right.data ptr address s target u done false ∧
        done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
        done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 23 := by
  intro supplied
  obtain ⟨loaded, reject, path⟩ :=
    rejectDer_of_weight flags weight member ordered selected spent seq pk size same enabled
      malformed
  rw [reject] at path
  exact ⟨loaded, reject, path.reached⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
