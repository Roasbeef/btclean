import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePayloadUpdate

/-!
  # The actual RV64 sequence bytes

  Checked claims:
  * The prior grant permits the unsigned word at offset 88 of the same row.
  * The same writer receives exactly four bytes again.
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

/-- The checked fifth field reaches the same writer method with the
sequence of the current edited input and its original caller link. -/
structure SequenceCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (u : State) : Prop where
  /-- The selected row is still current. -/
  held : InputHeld baseMem tx i h sig method ptr n u.mem
  /-- The digest includes the script count and payload. -/
  ready : WireWriter u.mem prior
  /-- The input helper retains its link and measured arguments. -/
  input : WireInputSlots u.mem (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The actual four-byte slice encodes this sequence. -/
  call : WireWordCall wireInputSP (btcdRV64WriteTxInBufBase + 180) held.item.sequence u

/-- The successful counted-byte return allows the caller to load and
send the sequence from the same record under its actual row grant. -/
theorem InputPort.sequenceCall (res : InputPort baseMem tx i h sig method ptr n prior 116 v) :
    ∃ u, CheckedTrace res.held.ctx.space.outputs.grant v u ∧
      SequenceCall baseMem tx i h sig method ptr n prior u := by
  have img := SigningSerial.inputMethod res.ready.linked
  have lift := CloneOutput.prior res.held.ctx.space
  obtain ⟨read, _, _, align⟩ := res.held.row
  obtain ⟨_, _, _, _, src, buf, _, cap⟩ := res.input
  obtain ⟨a, start, pc, top, thread, full, addr, parts, same⟩ :=
    wireSequenceRead (p := res.held.ctx.space.outputs.grant) img.1 img.2.1
      ((readable (by decide)).mono lift.2.1) (by decide)
      (Spend.rvSlot read align (by decide) (by decide) (by decide)) res.caller.1
      res.result.1 cap src buf (res.held.ctx.indexed res.held.active).fields.2.2.2.2
  rw [← res.pc] at start
  have lanes : WireLanes wireInputSP (btcdRV64WriteTxInBufBase + 148)
      res.held.item.sequence a := ⟨pc, top, thread.trans res.caller.2, full, addr, parts⟩
  obtain ⟨b, step, site, sp, g, room, arg, mem⟩ :=
    lanes.fill (prior := prior) (by rw [same]; exact res.ready) (by
      rw [same]
      exact wireSequenceSite img.1 img.2.1 (separate (by decide) (by decide) (by decide)))
  rw [same] at mem
  have frame : Framed v.mem b.mem buffer 8 :=
    mem.symm ▸ wireWord_frame _ res.held.item.sequence
  have ready := res.ready.buffered frame
  have input := wireInput_buffered res.input frame
  have code := SigningSerial.inputMethod ready.linked
  obtain ⟨u, trace, loc, link, stack, gor, obj, data, len, capacity, kept⟩ :=
    wireSequenceCall code.1 code.2.1 (readable (by decide)) (by decide)
      ⟨by decide, readable (by decide)⟩ ready.table sp input.2.1
  change b.pc = btcdRV64WriteTxInBufBase + 164 at site
  rw [← site] at trace
  have held : InputHeld baseMem tx i h sig method ptr n u.mem :=
    kept.symm ▸ res.held.buffered frame
  refine ⟨u, start.trans ((step.mono lift).trans (trace.mono lift)), held, kept.symm ▸ ready,
    kept.symm ▸ input, loc, link, ⟨stack, gor.trans g⟩, ⟨obj.trans input.2.2.1,
      data.trans arg, len, capacity.trans room⟩, ?_⟩
  change ShaReply.argument u.mem (u.regs 11) (u.regs 12) = Codec.encode res.held.item.sequence
  rw [data, arg, len, kept, mem]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
