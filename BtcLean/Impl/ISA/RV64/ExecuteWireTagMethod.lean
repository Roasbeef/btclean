import BtcLean.Impl.ISA.RV64.ExecuteWireTagPointer

/-!
  # The RV64 byte-order interface call

  Checked claims:
  * The value load and measured method slot select the exact four-byte encoder.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The linked JALR calls the installed little-endian method with
the loaded value word, the actual slice and the original order receiver. -/
theorem wireTagMethod
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (read : DataAccess p.readable (r 16) 4) (cell : DataAccess p.readable (r 13 + 32) 8)
    (target : readLE m (r 13 + 32) 8 = btcdRV64PutUint32Base) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 1266, r, m⟩ (fun t =>
      t.pc = btcdRV64PutUint32Base ∧ t.regs 1 = btcdRV64BinaryFastBase + 1288 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 14 ∧ t.regs 11 = r 10 ∧
      t.regs 12 = r 11 ∧ t.regs 13 = r 12 ∧ t.regs 14 = readLE m (r 16) 4 ∧ t.mem = m) := by
  rv_block mapped
  rw [target]
  exact ⟨read, cell, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
