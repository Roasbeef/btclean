import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsSave

/-!
  # The RV64 serializer calls the active output writer

  Checked claims:
  * The measured slot, version, writer and slice reach the linked call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Each active cursor invokes the base output writer with the measured
row, signed version and the caller's writer and scratch slice. -/
theorem serializerOutputsCall
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (slot : DataAccess p.readable (r 6) 8) (ver : DataAccess p.readable (r 5) 4) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 438, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteTxOutBufBase ∧ t.regs 1 = btcdRV64TxEncodeBodyBase + 464 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 128) 8 ∧
      t.regs 11 = readLE m (sp + 136) 8 ∧ t.regs 12 = readLE m (sp + 144) 4 ∧
      t.regs 13 = ((readLE m (r 5) 4).truncate 32).signExtend 64 ∧
      t.regs 14 = readLE m (r 6) 8 ∧ t.regs 15 = readLE m (sp + 152) 8 ∧
      t.regs 16 = readLE m (sp + 160) 8 ∧ t.regs 17 = readLE m (sp + 168) 8 ∧
      t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨slot, ver, ?_, ?_, ?_, ?_, ?_, ?_, _, .refl, rfl, rfl, top, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
