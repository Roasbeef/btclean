import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountCall
import BtcLean.Impl.ISA.SerializerAmount

/-!
  # The x86-64 amount request under the actual SHA contract

  Checked claims:
  * The original receiver consumes the eight-byte output amount under its measured call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- Each SHA write submits exactly the original amount read back from
the active row, including a blank SINGLE row containing all ones. -/
theorem AmountCall.request {size : hash.length = 20}
    (call : AmountCall tx i hash sig method ptr q n
      (SerializerOutputs.bytes (LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash sig size) method.toUInt32) n) u) :
    ShaWriteRequest (hashAccess call.live.held.ctx.space.outputs.grant)
      (btcdAMD64WriteTxOutBufBase + 109)
      (SerializerOutputs.bytes call.live.held.ctx.effective n)
      (Codec.encode call.live.held.item.value) u := by
  obtain ⟨obj, src, len, cap⟩ := call.args
  have ctx := call.live.held.ctx
  refine call.live.ready.request ctx.space call.pc.1 call.link call.caller.1 call.caller.2.1
    (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [src, len]; exact cloneRead (CloneOutput.prior ctx.space) (by decide)
  · rw [len, cap]
  · rw [src]; exact .inr (by decide)
  · rw [src, len]; decide
  · rw [src, len]; exact separate (by decide) (by decide) (by decide)
  · rw [src, len]; exact SerializerWord.read64 call.value
  have width : (Codec.encode call.live.held.item.value).length = 8 := encodeBitVecLE_length _ _
  have bound := call.live.held.room
  rw [width]
  exact lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) bound

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
