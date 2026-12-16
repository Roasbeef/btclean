import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireHash

/-!
  # The measured transaction ID in the RV64 SHA request

  Checked claims:
  * The first hash source is covered by the actual copied-row grant.
  * The prior stream and new 32-byte payload satisfy the counter bound.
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

/-- The input that corresponds to the serializer's current position. -/
def InputHeld.item (held : InputHeld baseMem tx i h sig method ptr n m) : TxIn :=
  held.ctx.effective.inputs.val[n]'held.active

/-- Even after any earlier complete records, the stream and one more
bounded field fit in the receiver's 64-bit byte counter. -/
theorem InputHeld.room (held : InputHeld baseMem tx i h sig method ptr n m) :
    (SerializerInputs.bytes held.ctx.effective n).length + 74 < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (SerializerInputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) held.ctx.space.bounds held.ctx.size n) 74)
    (by decide)

/-- A copied input is above the serializer's original data area.
Its first 32 bytes are readable through the particular input grant. -/
theorem WireHashCall.request (call : WireHashCall baseMem tx i h sig method ptr n u) :
    ShaWriteRequest (btcdRV64WriteOutPointBufBase + 92)
      (SerializerInputs.bytes call.held.ctx.effective n) call.held.item.prevout.txid.val u
      call.held.ctx.space.outputs.grant := by
  obtain ⟨obj, src, len, cap⟩ := call.args
  obtain ⟨read, fresh⟩ := call.held.row
  obtain ⟨high, limit, _⟩ := fresh
  refine call.ready.request call.pc.1 call.link call.caller.1 call.caller.2
    (by decide) (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ ?_
  · rw [src, len]
    simpa using read.field 0 32 (by decide)
  · rw [len, cap]
  · rw [src]; exact le_trans (by decide) high
  · rw [src, len]
    exact separate (by decide) (le_trans (Nat.add_le_add_left (by decide) _) limit)
      (.inl (le_trans (by decide) high))
  · rw [src, len]
    exact (call.held.ctx.indexed call.held.active).fields.1
  rw [call.held.item.prevout.txid.property]
  exact lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) call.held.room

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
