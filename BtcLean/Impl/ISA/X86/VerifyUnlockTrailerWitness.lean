import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerWritten

/-!
  # The complete method-one preimage at the measured Finalize setup

    The earlier checked states and both trailer calls refer to the same
  selected input and spent coin. The independent Script test remains
  separate from the first SHA finalization.

  Checked claims:
  * The selected P2PKH invocation buffers every preimage byte in its original receiver.
  * The SHA count, destination, checker and body remain accessible at +1045.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- Every declared writer reply leads to the full preimage and its
actual length at +1045. The original caller and contract inputs survive. -/
theorem existsTrailer_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) (extra : Memory)
    (tag payload : Memory) (rows : Nat → Fin 4 → Memory) (lock method : Memory) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1
    ∃ ptr address array v u t d ctor back call s start out y z r,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      InputsWritten tx.body i coin input hash sig.data size out y work extra ∧
      OutputsWritten tx.body i coin hash sig.data size y z tag payload rows ∧
      TrailerWritten tx.body i coin hash sig.data size z r lock method ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      r.pc = coreAMD64SignatureHashBase + 1045 ∧ r.regs 12 = word tx.body.outputs.val.length ∧
      (readLE r.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE r.mem (writerContext + 96) 8 = word pre.length ∧
      Core.Sha.Buffered r.mem writerContext pre ∧
      Core.CheckerFields r.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt r.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z,
      prior, count, inputs, outputs, bit, _⟩ :=
    existsOutputs_of_weight weight member ordered selected spent seq pk size same good last
      scratch first second work extra tag payload rows
  obtain ⟨r, done⟩ := outputs.trailer lock method
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z, r,
    prior, count, inputs, outputs, done, bit, done.pc, done.regs.2.2.2.1,
    done.source.flags.1, done.stream.count, done.stream, done.source.fields⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
