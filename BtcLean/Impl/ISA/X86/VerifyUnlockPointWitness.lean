import BtcLean.Impl.ISA.X86.VerifyUnlockPointReach

/-!
  # The actual first outpoint at the script comparison

  The two SHA responses have separate scratch arguments. The count,
  index, transaction and locking script observed here all belong to
  the same earlier choice of the caller and selected coin.

  Checked claims:
  * The nonempty writer reaches offset 709 after 36 additional bytes,
    with the selected index still in the stack and the current index zero.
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
open Core.Legacy (inputPrefix)
variable {sig pub : Script.Token} {b : BtcLean.Block} {coins : List Coin} {body : TxBody}

/-- The actual selection comparison sees the original selected index
and loop index zero. The receiver has exactly 36 additional bytes. -/
theorem FirstPoint.result (h : FirstPoint body i coin hash signature s out first second) :
    out.pc = coreAMD64SignatureHashBase + 709 ∧ out.regs 14 = 0 ∧
    (readLE out.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
    readLE out.mem (writerContext + 96) 8 = word ((inputPrefix body 1).length + 36) ∧
    Core.Sha.Buffered out.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        ((inputPrefix body 1).length + 36)) ∧
    Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt out.mem body := by
  obtain ⟨x, _, _, _, _, _, _, point, _, actual, live⟩ := h
  refine ⟨point.pc, live.regs.2.2.1, live.flags.1, ?_, actual, live.source.fields⟩
  have txid : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have number : (Codec.encode x.prevout.vout).length = 4 := rfl
  rw [live.stream.count, List.length_append, List.length_append, txid, number, Nat.add_assoc]

/-- The selected block input reaches the first outpoint comparison
for every choice of scratch at the version, count and outpoint calls. -/
theorem existsPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second a b : Memory) :
    ∃ ptr address array v u t d ctor back call s start out y,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      FirstPoint tx.body i coin hash sig.data out y a b ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      y.pc = coreAMD64SignatureHashBase + 709 ∧ y.regs 14 = 0 ∧
      (readLE y.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE y.mem (writerContext + 96) 8 = word ((inputPrefix tx.body 1).length + 36) ∧
      Core.Sha.Buffered y.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          ((inputPrefix tx.body 1).length + 36)) ∧
      Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, verdict, every⟩ :=
    (reachPoint_of_weight weight member ordered selected spent seq pk size same good last).witness
      scratch first second
  obtain ⟨y, point⟩ := every a b
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
    count, point, verdict, point.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
