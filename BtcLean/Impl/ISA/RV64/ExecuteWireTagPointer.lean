import BtcLean.Impl.ISA.RV64.ExecuteWireTagRange

/-!
  # The RV64 UInt32 descriptor comparison

  Checked claims:
  * The checked type comparison precedes the value load.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The type hash and pointer agree with the linked UInt32 branch. -/
theorem wireTagPointer
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (typ : r 15 = btcdRV64Uint32TypeBase) (hash : r 5 = 0x16d806e3) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 1242, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 1266 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  rw [hash, ite_eq_right (by decide)]
  rv_block mapped
  rw [typ, ite_eq_right (by decide)]
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
