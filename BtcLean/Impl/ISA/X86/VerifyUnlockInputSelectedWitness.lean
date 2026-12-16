import BtcLean.Impl.ISA.X86.VerifyUnlockInputSelectedReach

/-!
  # A witness at the selected record's script entry

  The count continuation supplies an actual path for every
  scratch assignment to all preceding writes.

  Checked claims:
  * The earlier caller, decision and same-spend script entry
    are realized together.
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

variable {body : TxBody} {mid : State}

open Core.Legacy (inputPrefix)
variable {sig pub : Script.Token} {b : BtcLean.Block} {coins : List Coin}

/-- The reached method-one caller traverses all preceding inputs and the
selected outpoint, with the exact matching prefix before the script scan. -/
theorem existsSelectedPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) :
    ∃ ptr address array v u t d ctor back call s start out y,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      SelectedPoint tx.body i coin input hash sig.data size out y work ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      y.pc = coreAMD64SignatureHashBase + 397 ∧ y.regs 14 = word i ∧
      (readLE y.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE y.mem (writerContext + 96) 8 = word ((inputPrefix tx.body 1).length + 41 * i + 36) ∧
      Core.Sha.Buffered y.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          ((inputPrefix tx.body 1).length + 41 * i + 36)) ∧
      Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, verdict, every⟩ :=
    (reachSelectedPoint_of_weight weight member ordered selected spent seq pk size same good
      last).witness scratch first second
  obtain ⟨y, point⟩ := every work
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
    count, point, verdict, point.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
