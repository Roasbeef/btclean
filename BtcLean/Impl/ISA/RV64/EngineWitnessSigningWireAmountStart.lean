import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountLive

/-!
  # The guarded RV64 output writer

  Checked claims:
  * The callee retains the original amount source, live caller and scratch slice.
  * The repeated save of the serializer link leaves the outer return word untouched.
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

/-- The writer is ready to read a granted output row and has kept
its first group of stores and all original arguments. -/
structure OutputStarted (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (t : State) : Prop where
  /-- The body cursor and all data are live. -/
  held : OutputHeld baseMem tx i h sig method ptr n t.mem
  /-- The writer still carries the prefix preceding the active output. -/
  ready : WireWriter t.mem prior
  /-- The next instruction checks the output pointer. -/
  pc : t.pc = btcdRV64WriteTxOutBufBase + 64
  /-- The new stack and thread are current. -/
  caller : t.regs 2 = wireOutputSP ∧ t.regs 27 = 0x6000
  /-- The actual callee link remains in the reserved word. -/
  link : readLE t.mem (wireOutputSP + 0) 8 = btcdRV64TxEncodeBodyBase + 464
  /-- The interface and the zero protocol remain live. -/
  writer : t.regs 10 = writerPtr ∧ t.regs 11 = hashPtr ∧ t.regs 12 = 0
  /-- The source register holds the copied output row. -/
  row : t.regs 14 = TxCopy.outputRow n
  /-- The caller supplied its original scratch slice. -/
  slice : t.regs 15 = buffer ∧ t.regs 16 = 8 ∧ t.regs 17 = 8

/-- The incoming link and the older caller word survive the guarded saves. -/
theorem OutputInvocation.start (inv : OutputInvocation baseMem tx i h sig method ptr n t) :
    ∃ v, CheckedTrace permissions t v ∧
      OutputStarted baseMem tx i h sig method ptr n
        (SerializerOutputs.bytes inv.held.ctx.effective n) v := by
  have img := SigningSerial.outputMethod inv.ready.linked
  have caller : t.regs 2 = wireOutputSP + 80 := inv.caller.1
  have safe : DisjointRead wireOutputSP 128 btcdRV64WriteTxOutBufBase
      btcdRV64WriteTxOutBuf.size := separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨v, step, pc, sp, g, tab, obj, proto, row, buf, len, cap, mem⟩ :=
    outputStart img.1 img.2.1 safe (writable (by decide) (by decide)) (by decide) caller
      (by rw [inv.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [inv.caller.2, inv.ready.guard, caller]; decide)
  rw [← inv.pc] at step
  have frame : Framed t.mem v.mem wireOutputSP 128 := mem.symm ▸ outputSaved_frame _
  have saved : readLE v.mem bodySP 8 = readLE t.mem bodySP 8 := by
    change readLE v.mem (wireOutputSP + 80) 8 = _
    rw [mem, outputSaved]
    simp (disch := decide) only [DisjointRead.read_field]
    rfl
  refine ⟨v, step, inv.held.stack frame (by decide) (by decide) saved,
    inv.ready.stack frame (by decide) (by decide), pc, ⟨sp, g.trans inv.caller.2⟩,
    ?_, ⟨tab.trans inv.writer.1, obj.trans inv.writer.2, proto.trans inv.versions.1⟩,
    row.trans inv.record, buf.trans inv.slice.1, len.trans inv.slice.2.1, cap.trans inv.slice.2.2⟩
  rw [mem, outputSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, inv.link]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
