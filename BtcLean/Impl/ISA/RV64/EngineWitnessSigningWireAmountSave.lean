import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountStart

/-!
  # The measured RV64 amount source

  Checked claims:
  * The byte load uses the actual 32-byte output grant.
  * The callee retains the link and all arguments above the spill area.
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

/-- All argument slots hold the actual words from the checked caller. -/
theorem OutputStarted.slots (v : OutputStarted baseMem tx i h sig method ptr n prior t) :
    let out := outputSpills t.mem wireOutputSP t.regs
    OutputSlots out (TxCopy.outputRow n) ∧ readLE out bodySP 8 = readLE t.mem bodySP 8 := by
  have link : ∀ m : Memory, readLE m bodySP 8 = readLE m (wireOutputSP + 80) 8 := fun _ => rfl
  dsimp only [OutputSlots, outputSpills]
  rw [link, link t.mem]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, readLE_store32,
    v.link, v.row, v.writer.1, v.writer.2.1, v.writer.2.2, v.slice.1, v.slice.2.1,
    v.slice.2.2, and_self, and_true, true_and]
  rfl

/-- The checked length guard and row touch lead to the actual amount load. -/
theorem OutputStarted.save (v : OutputStarted baseMem tx i h sig method ptr n prior t) :
    ∃ s, CheckedTrace v.held.ctx.space.outputs.grant t s ∧
      OutputLive baseMem tx i h sig method ptr n prior s.mem ∧
      s.pc = btcdRV64WriteTxOutBufBase + 88 ∧ s.regs 2 = wireOutputSP ∧ s.regs 27 = 0x6000 ∧
      s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr ∧ s.regs 14 = TxCopy.outputRow n ∧
      s.regs 15 = buffer ∧ s.regs 16 = 8 ∧ s.regs 17 = 8 := by
  have img := SigningSerial.outputMethod v.ready.linked
  have prior := CloneOutput.prior v.held.ctx.space
  have safe : DisjointRead wireOutputSP 144 btcdRV64WriteTxOutBufBase
      btcdRV64WriteTxOutBuf.size := separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨s, step, pc, sp, g, tab, obj, _, row, buf, len, cap, mem⟩ :=
    outputSave (p := v.held.ctx.space.outputs.grant) img.1 img.2.1 safe
      ((writable (by decide) (by decide)).mono prior.2.2) (by decide) v.caller.1
      (by rw [v.row]; exact ⟨Nat.mod_one _, by simpa using v.held.row.1.field 0 1 (by decide)⟩)
      v.slice.2.1
  rw [← v.pc] at step
  have frame : Framed t.mem s.mem wireOutputSP 144 := mem.symm ▸ outputSpills_frame _
  have slots := v.slots
  rw [← mem] at slots
  exact ⟨s, step, ⟨v.held.stack frame (by decide) (by decide) slots.2,
    v.ready.stack frame (by decide) (by decide), slots.1⟩, pc, sp, g.trans v.caller.2,
    tab.trans v.writer.1, obj.trans v.writer.2.1, row.trans v.row,
    buf.trans v.slice.1, len.trans v.slice.2.1, cap.trans v.slice.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
