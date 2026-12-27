import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireFrames

/-!
  # The RV64 outpoint hash update site

  Checked claims:
  * The effective outpoint row is dereferenced under its measured grant.
  * All 32 bytes of the transaction identifier reach the loaded SHA method.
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

/-- The live hash request and both saved frames at the first Write. -/
structure WireHashCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (u : State) : Prop where
  /-- The transaction and saved cursors are still current. -/
  held : InputHeld baseMem tx i h sig method ptr n u.mem
  /-- The receiver already contains the prefix before this input. -/
  ready : WireWriter u.mem (SerializerInputs.bytes held.ctx.effective n)
  /-- The outpoint writer retains its arguments and caller link. -/
  point : WirePointSlots u.mem (u.regs 11)
  /-- The input writer retains its own arguments and link as well. -/
  input : WireInputSlots u.mem (u.regs 11)
  /-- The next PC follows the actual dynamic method slot. -/
  pc : u.pc = btcdRV64ShaWriteBase ∧ u.regs 5 = btcdRV64ShaWriteBase
  /-- The SHA caller will test the returned error at offset 92. -/
  link : u.regs 1 = btcdRV64WriteOutPointBufBase + 92
  /-- The stack and goroutine registers identify this checked call. -/
  caller : u.regs 2 = wirePointSP ∧ u.regs 27 = 0x6000
  /-- The receiver and hash slice are the actual arguments to Write. -/
  args : u.regs 10 = hashPtr ∧ u.regs 11 = TxCopy.row (TxCopy.position i n method.toUInt32) ∧
    u.regs 12 = 32 ∧ u.regs 13 = 32

/-- The actual outpoint helper saves its frame and passes the first
32 bytes of the effective record through the original writer interface. -/
theorem PointInvocation.hashCall (inv : PointInvocation baseMem tx i h sig method ptr n t) :
    ∃ u, CheckedTrace inv.held.ctx.space.outputs.grant t u ∧
      WireHashCall baseMem tx i h sig method ptr n u := by
  have img := SigningSerial.pointMethod inv.ready.linked
  have caller : t.regs 2 = wirePointSP + 40 := inv.caller.1
  have safe : DisjointRead wirePointSP 104 btcdRV64WriteOutPointBufBase
      btcdRV64WriteOutPointBuf.size := separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨v, step, pc, sp, g, tab, obj, row, mem⟩ :=
    outpointStart img.1 img.2.1 safe (writable (by decide) (by decide)) (by decide) caller
      (by rw [inv.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [inv.caller.2, inv.ready.guard, caller]; decide)
  rw [← inv.pc] at step
  have frame : Framed t.mem v.mem wirePointSP 104 := mem.symm ▸ outpointSaved_frame _
  have held := inv.held.stack frame (by decide) (by decide) (by rw [mem]; exact inv.saved.2.2)
  have ready := inv.ready.stack frame (by decide) (by decide)
  have dst := SigningSerial.pointMethod ready.linked
  have prior := CloneOutput.prior inv.held.ctx.space
  obtain ⟨u, run, loc, link, top, thread, methodWord, digest, data, count, cap, same⟩ :=
    outpointHash (entry := btcdRV64ShaWriteBase) (p := inv.held.ctx.space.outputs.grant) (r := v.regs)
      dst.1 dst.2.1
      (by rw [row, inv.record]; exact inv.held.firstByte)
      (by rw [tab, inv.writer.1]; exact ⟨by decide, (readable (by decide)).mono prior.2.1⟩)
      (by rw [tab, inv.writer.1]; exact ready.table)
  rw [← pc] at run
  refine ⟨u, (step.mono prior).trans run, same.symm ▸ held, ?_, ?_, ?_, ⟨loc, methodWord⟩, link,
    ⟨top.trans sp, thread.trans (g.trans inv.caller.2)⟩, digest.trans (obj.trans inv.writer.2),
    data.trans (row.trans inv.record), count, cap⟩
  · change WireWriter u.mem (SerializerInputs.bytes inv.held.ctx.effective n)
    exact same.symm ▸ ready
  · rw [data, row, same, mem]; exact inv.saved.1
  rw [data, row, same, mem]
  exact inv.saved.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
