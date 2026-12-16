import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireReleaseReturn
import BtcLean.Impl.ISA.RV64.ExecuteWireTagReturn

/-!
  # The signing method at the RV64 BinaryWrite call

  Checked claims:
  * The checked callback loads the original writer and reaches BinaryWrite.
  * Both live interface arguments name the pinned types and the four-byte method.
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

/-- The reached BinaryWrite carries the writer, byte-order object,
and four actual method bytes alongside the serialized body. -/
structure TagEntry (baseMem : Memory) (method : UInt8) (prior : List UInt8) (s : State) : Prop where
  /-- The code, table and stream are unchanged. -/
  ready : WireWriter s.mem prior
  /-- The driver and signing continuations retain their saved words. -/
  support : WriterSupport baseMem s.mem
  /-- The callback's saved link is in its own frame. -/
  outer : readLE s.mem encoderSP 8 = btcdRV64DoubleHashRawBase + 176
  /-- The PC is at the actual binary writer. -/
  pc : s.pc = btcdRV64BinaryWriteBase
  /-- The call returns to the callback's error test. -/
  link : s.regs 1 = btcdRV64CalcSignatureHashFuncBase + 104
  /-- The callback stack and thread reach the writer. -/
  caller : s.regs 2 = encoderSP ∧ s.regs 27 = 0x6000
  /-- The first two words pass the original writer. -/
  writer : s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr
  /-- The second interface carries Go's little-endian byte order. -/
  order : s.regs 12 = btcdRV64LittleEndianITabBase ∧ s.regs 13 = btcdRV64ZeroBase
  /-- The third interface carries a UInt32 with the measured method value. -/
  value : s.regs 14 = btcdRV64Uint32TypeBase ∧ s.regs 15 = encoderSP + 60 ∧
    (readLE s.mem (s.regs 15) 4).truncate 32 = method.toUInt32.toBitVec

/-- The serializer return permits the checked copy and actual call.
The four-byte word ends immediately before the driver frame. -/
theorem EncoderReturned.tag (state : EncoderReturned baseMem method prior s) :
    ∃ t, CheckedTrace permissions s t ∧ TagEntry baseMem method prior t := by
  have code := SigningSerial.callback state.ready.linked
  have jump := state.ready.pool.binaryWriteTrampoline
  obtain ⟨t, path, pc, link, sp, gor, table, receiver, order, obj, typ, ptr, mem⟩ :=
    wireTagCall code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide))
      jump.1 jump.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (readable (by decide)) (writable (by decide) (by decide)) (by decide)
      state.caller.1 state.result.1
  rw [← state.pc] at path
  have frame : Framed s.mem t.mem (encoderSP + 60) 4 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨t, path, state.ready.caller frame (by decide) (by decide),
    state.support.stack frame (by decide) (by decide), ?_, pc, link, ⟨sp, gor.trans state.caller.2⟩,
    ⟨table.trans state.support.table, receiver.trans state.support.receiver⟩,
    ⟨order, obj⟩, typ, ptr, ?_⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), state.slots.outer]
  rw [ptr, mem, readLE_store32, state.slots.tag]

/-- Reading the actual pointer supplies exactly the four encoded method bytes. -/
theorem TagEntry.argument (entry : TagEntry baseMem method prior s) :
    ShaReply.argument s.mem (s.regs 15) 4 = Codec.encode method.toUInt32 :=
  SerializerWord.read32 entry.value.2.2

/-- The byte-order interface dispatches through the installed PutUint32 cell. -/
theorem TagEntry.slot (entry : TagEntry baseMem method prior s) :
    readLE s.mem (s.regs 12 + 32) 8 = btcdRV64PutUint32Base := by
  rw [entry.order.1]
  exact entry.ready.pool.putUint32Slot

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
