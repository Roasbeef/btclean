import BtcLean.Impl.ISA.RV64.ExecuteWireTagRestore

/-!
  # The RV64 binary writer sends the method

  Checked claims:
  * The actual size, slice pointer and writer pair supply the indirect SHA call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The writer reloads the size for both bounds, the slice pointer,
and the two interface words before calling the measured method. -/
theorem wireTagSend {entry : Word}
    (mapped : Mapped btcdRV64BinaryWriteBase btcdRV64BinaryWrite m)
    (ex : TextAccess p btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (top : r 2 = sp)
    (len : DataAccess p.readable (sp + 88) 8)
    (ptr : DataAccess p.readable (sp + 200) 8)
    (tab : DataAccess p.readable (sp + 216) 8)
    (cell : DataAccess p.readable (readLE m (sp + 216) 8 + 24) 8)
    (recv : DataAccess p.readable (sp + 224) 8)
    (target : readLE m (readLE m (sp + 216) 8 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64BinaryWriteBase + 116, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64BinaryWriteBase + 134 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 224) 8 ∧
      t.regs 11 = readLE m (sp + 200) 8 ∧ t.regs 12 = readLE m (sp + 88) 8 ∧
      t.regs 13 = readLE m (sp + 88) 8 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, target]
  exact ⟨len, ptr, tab, cell, recv, _, .refl, site, by repeat' first | constructor | exact top⟩

end BtcLean.Impl.ISA.RV64.Execute
