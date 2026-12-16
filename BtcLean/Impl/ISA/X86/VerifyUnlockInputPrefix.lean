import BtcLean.Impl.ISA.X86.VerifyUnlockInputOther

/-!
  # The signing index determines the completed input count

  Before the selected record each input contributed its 36-byte
  outpoint, a zero script byte and the original four-byte sequence.

  Checked claims:
  * The selected record begins just after the version, count and
    41 bytes per preceding input.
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

/-- Every complete record before the signing input contributes 41 bytes. -/
theorem inputBytes_before (valid : i < body.inputs.val.length)
    (size : hash.length = 20) (before : j ≤ i) :
    (inputBytes body i hash signature size j).length =
      (Core.Legacy.inputPrefix body 1).length + 41 * j := by
  induction j with
  | zero => rw [inputBytes, ← Core.Legacy.inputPrefix_eq valid, Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    have active : j < body.inputs.val.length := by omega
    rw [inputBytes_other valid size active (by omega)]
    simp only [pointChunk, List.length_append, body.inputs.val[j].prevout.txid.property,
      show (Codec.encode body.inputs.val[j].prevout.vout).length = 4 from rfl,
      show (Codec.encode body.inputs.val[j].sequence).length = 4 from rfl,
      List.length_cons, List.length_nil, ih (by omega)]
    omega

/-- The cursor that has passed all earlier inputs holds the initial
bytes of the independent signing preimage up to the selected outpoint. -/
theorem InputCursor.prefix (size : hash.length = 20)
    (h : InputCursor body i coin hash signature j (inputBytes body i hash signature size j) s)
    (before : j ≤ i) :
    Core.Sha.Buffered s.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        ((Core.Legacy.inputPrefix body 1).length + 41 * j)) := by
  have valid := h.source.valid
  rw [← inputBytes_before (signature := signature) valid size before, inputBytes,
    Core.Legacy.records_take (method := 1) valid
      (fun stop => (show ¬Script.Sighash.isSingle 1 from by decide) stop.1) size]
  · exact h.stream
  exact Nat.le_trans before valid.le

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
