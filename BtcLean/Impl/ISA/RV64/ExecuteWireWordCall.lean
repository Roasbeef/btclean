import BtcLean.Impl.ISA.RV64.ExecuteWireWordRead

/-!
  # The RV64 four-byte writer calls

  Checked claims:
  * Both calls get the same measured method and four-byte argument shape.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The index call uses the saved writer's method and passes
the new four bytes with the capacity from the same cursor. -/
theorem wireIndexCall {table entry : Word}
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (read : Span p.readable sp 104) (aligned : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = entry)
    (top : r 2 = sp) (address : readLE m (sp + 48) 8 = table)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteOutPointBufBase + 140, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteOutPointBufBase + 156 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 56) 8 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = 4 ∧ t.regs 13 = r 5 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, address, method, BitVec.reduceAdd, site]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), slot,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, top, by repeat' constructor⟩

/-- The sequence call uses the saved writer's method and passes
the new four bytes with the capacity from the same cursor. -/
theorem wireSequenceCall {table entry : Word}
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (slot : DataAccess p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = entry)
    (top : r 2 = sp) (address : readLE m (sp + 88) 8 = table)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteTxInBufBase + 164, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteTxInBufBase + 180 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 96) 8 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = 4 ∧ t.regs 13 = r 5 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, address, method, BitVec.reduceAdd, site]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), slot,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
