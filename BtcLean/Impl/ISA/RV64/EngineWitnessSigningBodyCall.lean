import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchState
import BtcLean.Impl.ISA.RV64.ExecuteSerializerPublish

/-!
  # The serializer enters the linked RV64 body method

  Checked claims:
  * The actual scratch pointer reaches both copies of the slice.
  * The body call reads all five saved arguments from this encoder frame.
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

/-- The checked call after the two runtime replies restores the body
and writer arguments, forwarding the actual allocated scratch slice. -/
structure BodyCall (b d : State) : Prop where
  /-- The trace starts on return from the allocator. -/
  trace : CheckedTrace permissions b d
  /-- The call reaches the transaction-body entry. -/
  pc : d.pc = btcdRV64TxEncodeBodyBase
  /-- The actual link points at the result save. -/
  link : d.regs 1 = btcdRV64TxEncodeBase + 202
  /-- The stack pointer and thread are those of the serializer. -/
  caller : d.regs 2 = serializerSP ∧ d.regs 27 = 0x6000
  /-- The first argument identifies the working transaction. -/
  tx : d.regs 10 = signingSP + 72
  /-- The next two words identify the writer and its receiver. -/
  writer : d.regs 11 = writerPtr ∧ d.regs 12 = hashPtr
  /-- The caller requests protocol version zero and base encoding. -/
  mode : d.regs 13 = 0 ∧ d.regs 14 = 1
  /-- The actual scratch argument has length and capacity eight. -/
  slice : d.regs 15 = buffer ∧ d.regs 16 = 8 ∧ d.regs 17 = 8
  /-- The same channel handle is captured for the deferred release. -/
  mem : d.mem = serializerArmed b.mem serializerSP buffer channel

/-- The installed encoder publishes the measured slice and closure,
then forwards all eight arguments to the body writer. -/
theorem ScratchAt.invoke (state : ScratchAt method k b) : ∃ d, BodyCall b d := by
  have code := SigningSerial.encode state.linked
  have write : Span permissions.writable serializerSP 160 :=
    writable (by decide) (by decide)
  have safe : DisjointRead serializerSP 160 btcdRV64TxEncodeBase btcdRV64TxEncode.size :=
    separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨u, start, site, top, thread, ptr, cap, len, mem⟩ :=
    serializerInstall code.1 code.2.1 safe write (by decide) state.caller.1
  rw [← state.pc] at start
  rw [state.ptr] at ptr mem
  have first : Framed b.mem u.mem (serializerSP + 128) 24 := mem.symm ▸ serializerSlice_frame
  obtain ⟨v, arm, pos, sp, gor, addr, capacity, size, heap⟩ :=
    serializerArm (first.mapped (safe.storeField 128 24 (by decide)) code.1) code.2.1 safe
      write (by decide) top ⟨by decide, readable (by decide)⟩ len cap
  rw [← site] at arm
  rw [first _ _ (separate (by decide) (by decide) (by decide)), state.images.channel,
    ptr, mem] at heap
  change v.mem = serializerArmed b.mem serializerSP buffer channel at heap
  have all : Framed b.mem v.mem (serializerSP + 71) 89 := heap.symm ▸ serializerArmed_frame
  obtain ⟨d, enter, pc, link, stack, g, tx, table, obj, ver, mode, buf, n, room, result⟩ :=
    serializerBody (all.mapped (safe.storeField 71 89 (by decide)) code.1) code.2.1
      (readable (by decide)) (by decide) sp
  rw [← pos] at enter
  rw [all _ _ (separate (by decide) (by decide) (by decide)), state.slots.tx] at tx
  rw [all _ _ (separate (by decide) (by decide) (by decide)), state.slots.table] at table
  rw [all _ _ (separate (by decide) (by decide) (by decide)), state.slots.receiver] at obj
  rw [all _ _ (separate (by decide) (by decide) (by decide)), serializerWord,
    state.slots.protocol] at ver
  rw [all _ _ (separate (by decide) (by decide) (by decide)), serializerWord,
    state.slots.mode] at mode
  exact ⟨d, (start.trans arm).trans enter, pc, link,
    ⟨stack, g.trans (gor.trans (thread.trans state.caller.2))⟩, tx, ⟨table, obj⟩,
    ⟨ver, mode⟩, ⟨buf.trans (addr.trans ptr), n.trans size, room.trans capacity⟩,
    result.trans heap⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
