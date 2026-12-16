import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountLive

/-!
  # The guarded x86-64 output helper

  Checked claims:
  * The actual call saves the row, link and buffer before the amount load.
  * The one-byte row check uses the original grant.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- Both sets of output spills preserve every byte of the previous
transaction prefix. The measured length is eight at the checked branch. -/
theorem OutputInvocation.start (inv : OutputInvocation tx i hash sig method ptr q n s) :
    ∃ u, CheckedTrace inv.held.ctx.space.outputs.grant s u ∧
      OutputLive tx i hash sig method ptr q n
        (SerializerOutputs.bytes inv.held.ctx.effective n) u.mem ∧
      u.pc = btcdAMD64WriteTxOutBufBase + 85 ∧ u.fsBase = s.fsBase ∧
      u.regs = put (put (put s.regs 4 (wireOutputSP + 72)) 5 (wireOutputSP + 72)) 4
        wireOutputSP := by
  have img := SigningSerial.outputMethod inv.ready.linked
  have prev := CloneOutput.prior inv.held.ctx.space
  obtain ⟨top, _, gor, _, _, _⟩ := inv.caller
  obtain ⟨_, t, first, pc, regs, seg, mem⟩ :=
    wireAmountStart (p := inv.held.ctx.space.outputs.grant) (sp := wireOutputSP)
      (r := s.regs) (f := s.flags) (fs := s.fsBase) img.1 img.2.1
      (wireWritable prev (by decide) (by decide))
      (by rw [gor]; exact cloneRead prev (by decide))
      (by rw [gor, inv.ready.guard]; decide) top
  rw [← inv.pc] at first
  have frame : Framed s.mem t.mem wireOutputSP 144 := mem.symm ▸ amountSaved_frame _ _ _
  have ready := inv.ready.stack frame (by decide) (by decide)
  have dst := SigningSerial.outputMethod ready.linked
  have sp : t.regs 4 = wireOutputSP := by rw [regs]; rfl
  have row : t.regs 6 = s.regs 6 := by rw [regs]; rfl
  obtain ⟨_, u, step, loc, same, fs, saves⟩ :=
    wireAmountSave (p := inv.held.ctx.space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) dst.1 dst.2.1
      (by rw [row, inv.record]; simpa using inv.held.row.field 0 1 (by decide))
      (by rw [sp]; exact wireWritable prev (by decide) (by decide))
      (by rw [regs]; exact inv.slice.2.1)
  rw [← pc] at step
  rw [sp] at saves
  have next : Framed t.mem u.mem wireOutputSP 144 := saves.symm ▸ amountSpills_frame _ _ _
  have held := inv.held.after (WireFrame.stack frame (by decide) (by decide)) (by decide)
  refine ⟨u, first.trans step, ⟨held.after (WireFrame.stack next (by decide) (by decide))
    (by decide), ready.stack next (by decide) (by decide), ?_⟩, loc, fs.trans seg,
    same.trans regs⟩
  rw [saves, mem, regs]
  exact inv.saved

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
