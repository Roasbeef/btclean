import BtcLean.Impl.ISA.X86.VerifyUnlockInputsWritten

/-!
  # The complete signing prefix at the output stage

  The reached input cursor gives every serialized record in order.
  The independent signing rule fixes both the contents and the count.

  Checked claims:
  * At the first output branch the receiver contains the exact
    method-one signing preimage through all input records.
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

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {size : hash.length = 20} {work : Nat → Fin 4 → Memory} {extra : Memory}

/-- The version, input count, 41 bytes per record and the selected
script's payload are the complete input portion of the signing stream. -/
def inputsLength (body : TxBody) (hash signature : List UInt8) : Nat :=
  (Core.Legacy.inputPrefix body 1).length + 41 * body.inputs.val.length +
    (Spend.keyHashCode hash signature).length

/-- The exhausted index, receiver count and buffered preimage agree
with the independent signing rule. The caller still holds the same
selected coin, checker and transaction. -/
theorem InputsWritten.result
    (h : InputsWritten body i coin input hash signature size s out work extra) :
    out.pc = coreAMD64SignatureHashBase + 960 ∧ out.regs 14 = word body.inputs.val.length ∧
    (readLE out.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
    readLE out.mem (writerContext + 96) 8 = word (inputsLength body hash signature) ∧
    Core.Sha.Buffered out.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        (inputsLength body hash signature)) ∧
    Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt out.mem body := by
  have valid := h.live.source.valid
  have len : (inputBytes body i hash signature size body.inputs.val.length).length =
      inputsLength body hash signature := by
    rw [inputBytes, Core.Legacy.records_length valid size le_rfl, ite_eq_left valid]
    rfl
  refine ⟨h.pc, h.live.regs.2.2.1, h.live.flags.1, by rw [h.live.stream.count, len], ?_,
    h.live.source.fields⟩
  rw [← len, inputBytes, Core.Legacy.records_take (method := 1) valid
    (fun stop => (show ¬Script.Sighash.isSingle 1 from by decide) stop.1) size]
  · exact h.live.stream
  exact le_rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
