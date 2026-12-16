import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyData

/-!
  # The caller and deferred release at RV64 body entry

  Checked claims:
  * The active closure names the same channel and buffer.
  * All five saved arguments remain exact, and no byte of the allocation has been used.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The armed release captures the linked method and actual channel,
with a second slice identical to the one passed to the body writer. -/
def ActiveDefer (m : Memory) : Prop :=
  readLE m (serializerSP + 71) 1 = 1 ∧
  readLE m (serializerSP + 88) 8 = btcdRV64TxEncodeDeferBase ∧
  readLE m (serializerSP + 96) 8 = channel ∧
  readLE m (serializerSP + 104) 8 = buffer ∧
  readLE m (serializerSP + 112) 8 = 8 ∧ readLE m (serializerSP + 120) 8 = 8 ∧
  readLE m (serializerSP + 128) 8 = buffer ∧
  readLE m (serializerSP + 136) 8 = 8 ∧ readLE m (serializerSP + 144) 8 = 8 ∧
  readLE m (serializerSP + 152) 8 = serializerSP + 88

/-- The checked body entry has the actual armed release closure. -/
theorem BodyCall.active (call : BodyCall b d) : ActiveDefer d.mem := by
  rw [call.mem]
  exact serializerArmed_fields b.mem serializerSP buffer channel

/-- The release setup preserves the incoming links and argument slots. -/
theorem BodyCall.slots (call : BodyCall b d) (state : ScratchAt method k b) :
    SerializerSlots method d.mem := by
  obtain ⟨link, outer, tx, table, receiver, proto, mode, tag⟩ := state.slots
  constructor
  all_goals rw [call.frame _ _ (separate (by decide) (by decide) (by decide))]
  exacts [link, outer, tx, table, receiver, proto, mode, tag]

/-- The reached buffer has not yet received its first serialized bytes. -/
theorem BodyCall.zero (call : BodyCall b d) (state : ScratchAt method k b)
    (j : Nat) (hj : j < 8) : d.mem (d.regs 15 + word j) = 0 := by
  rw [call.slice.1]
  have clear := state.clear j hj
  rw [state.ptr] at clear
  have gap : DisjointRead (serializerSP + 71) 89 buffer 8 :=
    separate (by decide) (by decide) (by decide)
  exact (call.frame.byte gap hj).trans clear

/-- The closure only uses local stack slots, retaining all prior code. -/
theorem BodyCall.kept (call : BodyCall b d) :
    Core.Heap.Preserved live old 296 b.mem d.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
