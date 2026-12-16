import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveCall

/-!
  # The serializer links and five saved arguments

  Checked claims:
  * The receive destination lies below all caller argument slots.
  * Five measured arguments and the signing method remain readable.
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

/-- The encoder retains its incoming link and the callback's own
link, transaction pointer and four other arguments at their real widths. -/
structure SerializerSlots (method : UInt8) (m : Memory) : Prop where
  /-- The callback's continuation is stored just above private scratch. -/
  link : readLE m serializerSP 8 = btcdRV64CalcSignatureHashFuncBase + 60
  /-- The driver's continuation survives the upper spills. -/
  outer : readLE m encoderSP 8 = btcdRV64DoubleHashRawBase + 176
  /-- The first argument points to the edited transaction. -/
  tx : readLE m (serializerSP + 168) 8 = signingSP + 72
  /-- The interface argument names the writer table. -/
  table : readLE m (serializerSP + 176) 8 = writerPtr
  /-- The writer receiver is the initialized digest. -/
  receiver : readLE m (serializerSP + 184) 8 = hashPtr
  /-- The protocol version is zero. -/
  protocol : (readLE m (serializerSP + 192) 4).truncate 32 = 0
  /-- The selected mode is base encoding. -/
  mode : (readLE m (serializerSP + 196) 4).truncate 32 = 1
  /-- The signing method remains in the caller's own frame. -/
  tag : (readLE m (encoderSP + 56) 4).truncate 32 = method.toUInt32.toBitVec

/-- All stores through the nonblocking receive call stay in the measured frame. -/
theorem ReceiveCall.frame (call : ReceiveCall g k) :
    Framed g.mem k.mem serializerSP 200 := by
  rw [call.mem]
  exact serializerHeap_frame

/-- Both saved links and the full input arguments come from the
previously reached registers and stack, with the tag outside the frame. -/
theorem ReceiveCall.slots (call : ReceiveCall g k) (enc : EncoderCall method f g) :
    SerializerSlots method k.mem := by
  have fields := serializerHeap_fields g.mem serializerSP g.regs
  rw [← call.mem] at fields
  obtain ⟨link, _, _, _, _, oldLink, tx, table, receiver, protocol, mode⟩ := fields
  rw [show serializerSP + 0 = serializerSP by decide] at link
  rw [show serializerSP + 160 = encoderSP by decide, enc.ret] at oldLink
  rw [enc.mode.1] at protocol
  rw [enc.mode.2] at mode
  exact ⟨link.trans enc.link, oldLink, tx.trans enc.body, table.trans enc.writer.1,
    receiver.trans enc.writer.2, protocol, mode,
    by rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), enc.tag]⟩

/-- The receive's local destination is a nil slice and the deferred
return of a buffer has not been armed. -/
theorem ReceiveCall.locals (call : ReceiveCall g k) :
    readLE k.mem (serializerSP + 71) 1 = 0 ∧ readLE k.mem (serializerSP + 72) 8 = 0 ∧
    readLE k.mem (serializerSP + 80) 8 = 0 ∧ readLE k.mem (serializerSP + 152) 8 = 0 ∧
    readLE k.mem (serializerSP + 128) 8 = 0 ∧ readLE k.mem (serializerSP + 136) 8 = 0 ∧
    readLE k.mem (serializerSP + 144) 8 = 0 := by
  rw [call.mem]
  obtain ⟨_, bit, err, msg, slot, _⟩ := serializerHeap_fields g.mem serializerSP g.regs
  exact ⟨bit, err, msg, slot, emptyElement_fields ..⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
