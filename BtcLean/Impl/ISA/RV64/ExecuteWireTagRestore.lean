import BtcLean.Impl.ISA.RV64.ExecuteWireTagBack

/-!
  # Returning from the RV64 fast encoder

  Checked claims:
  * The UInt32 continuation jumps to the checked epilogue with the binary writer link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The linked return branch and RET restore the binary writer's own stack. -/
theorem wireTagRestore
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64BinaryWriteBase + 116) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 1288, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryWriteBase + 116 ∧ t.regs 2 = r 2 + 184 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rv_block mapped
  rw [saved]
  exact ⟨read, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
