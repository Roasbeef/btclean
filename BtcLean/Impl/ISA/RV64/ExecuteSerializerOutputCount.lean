import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputCount

/-!
  # The measured RV64 output count call

  Checked claims:
  * The completed input cursor leaves the transaction base in x5.
  * The count call reads the output length and restores the writer interface.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The encoder reads the output count from the live transaction
and calls the CompactSize writer with the saved writer and scratch slice. -/
theorem serializerOutputCount
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (access : DataAccess p.readable (r 5 + 40) 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 362, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase ∧ t.regs 1 = btcdRV64TxEncodeBodyBase + 384 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 128) 8 ∧
      t.regs 11 = readLE m (sp + 136) 8 ∧ t.regs 12 = readLE m (sp + 144) 4 ∧
      t.regs 13 = readLE m (r 5 + 40) 8 ∧
      t.regs 14 = readLE m (sp + 152) 8 ∧ t.regs 15 = readLE m (sp + 160) 8 ∧
      t.regs 16 = readLE m (sp + 168) 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨access, ?_, ?_, ?_, ?_, ?_, ?_, _, .refl, rfl, rfl, top, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
