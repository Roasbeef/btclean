import BtcLean.Impl.ISA.RV64.ExecuteWireLockBytes

/-!
  # The measured RV64 lock-time call

  Checked claims:
  * The caller restores its writer and capacity and jumps through the measured slot.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The last four-byte argument reaches SHA through the same loaded
writer with the reached receiver and caller link. -/
theorem wireLockCall {entry tab : Word}
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (align : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (tab + 24) 8)
    (top : r 2 = sp) (writer : readLE m (sp + 128) 8 = tab)
    (method : readLE m (tab + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 532, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64TxEncodeBodyBase + 548 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = readLE m (sp + 136) 8 ∧ t.regs 11 = r 11 ∧ t.regs 12 = 4 ∧
      t.regs 13 = readLE m (sp + 168) 8 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, writer, method, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), slot, ?_⟩
  iterate 2
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, site, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
