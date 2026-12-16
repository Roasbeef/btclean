import BtcLean.Impl.ISA.RV64.ExecuteWireTagSelect

/-!
  # The RV64 UInt32 candidate hash range

  Checked claims:
  * Both lower thresholds use the loaded discriminator.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Both lower thresholds select the candidate UInt32 range. -/
theorem wireTagRange
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (hash : r 5 = 0x16d806e3) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 924, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 1242 ∧ t.regs 5 = 0x16d806e3 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  rw [hash, ite_eq_right (by decide)]
  iterate 2
    rv_block mapped
    rw [hash, ite_eq_left (by decide)]
  exact ⟨_, .refl, by repeat' first | constructor | exact hash⟩

end BtcLean.Impl.ISA.RV64.Execute
