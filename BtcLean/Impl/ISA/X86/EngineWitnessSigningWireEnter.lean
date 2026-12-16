import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePoint

/-!
  # The x86-64 transaction input to outpoint transfer

  Checked claims:
  * The bounded input prologue and nil check reach the actual nested writer.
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

/-- The reached input writer allocates its frame, checks the current
input row and passes the same row to the linked outpoint writer. -/
theorem InputInvocation.enter (inv : InputInvocation tx i hash sig method ptr q n s) :
    ∃ u, CheckedTrace (hashAccess inv.held.ctx.space.outputs.grant) s u ∧
      PointInvocation tx i hash sig method ptr q n u := by
  have img := SigningSerial.inputMethod inv.ready.linked
  have prior := CloneOutput.prior inv.held.ctx.space
  obtain ⟨top, _, gor, tls, low, high⟩ := inv.caller
  obtain ⟨_, t, first, pc, regs, seg, mem⟩ :=
    wireInputStart (p := inv.held.ctx.space.outputs.grant) (sp := wireInputSP)
      (r := s.regs) (f := s.flags) (fs := s.fsBase) img.1 img.2.1
      (wireWritable prior (by decide) (by decide))
      (by rw [gor]; exact cloneRead prior (by decide))
      (by rw [gor, inv.ready.guard]; decide) top
  rw [← inv.pc] at first
  have frame : Framed s.mem t.mem wireInputSP 144 := mem.symm ▸ inputSaved_frame _ _ _
  have ready := inv.ready.stack frame (by decide) (by decide)
  have held := inv.held.stack frame (by decide) (by decide)
  have sp : t.regs 4 = wireInputSP := by rw [regs]; rfl
  have row : t.regs 6 = s.regs 6 := by rw [regs]; rfl
  have saved : WireInputSlots t.mem (s.regs 6) := mem.symm ▸ inv.saved
  have dst := SigningSerial.inputMethod ready.linked
  obtain ⟨_, u, go, target, args, fs, kept⟩ :=
    wireOutpoint (p := inv.held.ctx.space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) dst.1 dst.2.1
      (by rw [row, inv.record]; exact inv.held.firstByte)
      (by rw [sp]; exact wireWritable prior (by decide) (by decide))
  rw [← pc] at go
  rw [sp] at args kept
  have push : Framed t.mem u.mem (wireInputSP - 8) 8 := by
    rw [kept]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨u, hashAccess_trace (first.trans go), held.stack push (by decide) (by decide),
    ready.stack push (by decide) (by decide), ?_, target, ?_, ?_, ?_, ?_, ?_⟩
  · rw [args, regs]
    exact saved.keep (WireFrame.stack push (by decide) (by decide)) (by decide)
  · rw [args, kept]; exact readLE_store64 ..
  · rw [args, regs]
    exact ⟨rfl, rfl, gor, fs.trans (seg.trans tls), low, high⟩
  · rw [args, regs]; exact inv.writer
  · rw [args, regs]; exact inv.record
  rw [args, regs]; exact inv.slice

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
