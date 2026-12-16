import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountCall
import BtcLean.Impl.ISA.SerializerAmount

/-!
  # The measured amount as an RV64 stream argument

  Checked claims:
  * The writer receives precisely the independent eight-byte encoding.
  * The prefix and amount fit the live SHA length counter.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The length of the submitted prefix permits one more full output,
including a script of up to one MiB. -/
theorem OutputHeld.room (held : OutputHeld baseMem tx i h sig method ptr n m) :
    (SerializerOutputs.bytes held.ctx.effective n).length + (17 + 2 ^ 20) < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (SerializerOutputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) held.ctx.space.bounds held.ctx.size n)
      (17 + 2 ^ 20)) (by decide)

/-- The method receives the actual little-endian amount and the exact
stream that preceded this output under the measured caller links. -/
theorem AmountCall.request (call : AmountCall baseMem tx i h sig method ptr n t) :
    ShaWriteRequest (btcdRV64WriteTxOutBufBase + 168)
      (SerializerOutputs.bytes call.held.ctx.effective n)
      (Codec.encode call.held.item.value) t := by
  obtain ⟨obj, addr, len, cap⟩ := call.args
  refine call.ready.request call.pc.1 call.ret call.caller.1 call.caller.2
    (by decide) (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ ?_
  · rw [addr, len]; exact readable (by decide)
  · rw [len, cap]
  · rw [addr]; decide
  · rw [addr, len]; exact separate (by decide) (by decide) (by decide)
  · rw [addr, len]; exact SerializerWord.read64 call.value
  have size : (Codec.encode call.held.item.value).length = 8 := encodeBitVecLE_length _ _
  have bound := call.held.room
  rw [size]
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
