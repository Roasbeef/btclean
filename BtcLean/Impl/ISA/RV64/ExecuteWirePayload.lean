import BtcLean.Impl.ISA.RV64.ExecuteWireLength

/-!
  # The RV64 counted-byte payload call

  Checked claims:
  * Success of the count call leads to the complete saved slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The writer method comes from the saved table. Every successful
count write invokes it on the original slice, even at length zero. -/
theorem variablePayload {table entry : Word}
    (mapped : Mapped btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf m)
    (ex : TextAccess p btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf.size)
    (read : Span p.readable sp 128) (aligned : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = entry)
    (top : r 2 = sp) (ok : r 10 = 0) (address : readLE m (sp + 72) 8 = table)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteVarBytesBufBase + 86, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteVarBytesBufBase + 116 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 80) 8 ∧
      t.regs 11 = readLE m (sp + 96) 8 ∧ t.regs 12 = readLE m (sp + 104) 8 ∧
      t.regs 13 = readLE m (sp + 112) 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, address, method, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), slot, ?_⟩
  iterate 4
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, site, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
