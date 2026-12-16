import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagWriter

/-!
  # The RV64 method writer request

  Checked claims:
  * Both counted vectors, lock time and final method fit the receiver count.
  * The actual four-byte slice satisfies the checked SHA request.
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

/-- The edited output bound covers the counted fields. The two last
four-byte words are lock time and the signing method. -/
theorem signingMethodRoom (bounds : TxLimits body) (size : h.length = 20) :
    let msg := LegacySigning.modified body i (LegacyInputs.keyHashScript h sig size)
      method.toUInt32
    (Codec.encode msg).length + (Codec.encode method.toUInt32).length < 2 ^ 64 := by
  intro msg
  have bound := SerializerOutputs.bound (i := i) (sig := sig) (method := method.toUInt32)
    bounds size msg.outputs.val.length
  rw [← SerializerOutputs.complete msg, List.length_append,
    show (Codec.encode msg.lockTime).length = 4 from encodeBitVecLE_length _ _,
    show (Codec.encode method.toUInt32).length = 4 from encodeBitVecLE_length _ _]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right bound 4) 4) (by decide)

/-- The actual granted four-byte source is readable and separate
from the active SHA receiver and every allowed service spill. -/
theorem TagWriter.request (writer : TagWriter baseMem method prior t)
    (fits : prior.length + (Codec.encode method.toUInt32).length < 2 ^ 64) :
    ShaWriteRequest (btcdRV64BinaryWriteBase + 134) prior (Codec.encode method.toUInt32) t := by
  obtain ⟨ptr, len, cap⟩ := writer.slice
  refine writer.held.ready.request writer.pc writer.link writer.caller.1 writer.caller.2
    (by decide) (by decide) (by decide) writer.receiver ?_ ?_ ?_ ?_ writer.payload fits
  · rw [ptr, len]; exact writer.held.fresh.1.2.1
  · rw [len, cap]
  · rw [ptr]; decide
  rw [ptr, len]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
