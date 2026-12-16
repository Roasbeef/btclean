import BtcLean.Impl.ISA.RV64.ExecuteWireTagInspect

/-!
  # The fast RV64 encoder selects UInt32

  Checked claims:
  * The measured hash and pointer select the upper half of the linked dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The fast encoder loads the discriminator on its actual argument,
leaving the original slice, byte order and value pointer available. -/
theorem wireTagSelect
    (mapped : Mapped btcdRV64BinaryFastBase btcdRV64BinaryFast m)
    (ex : TextAccess p btcdRV64BinaryFastBase btcdRV64BinaryFast.size)
    (typ : r 15 = btcdRV64Uint32TypeBase)
    (read : DataAccess p.readable (btcdRV64Uint32TypeBase + 16) 4)
    (hash : readLE m (btcdRV64Uint32TypeBase + 16) 4 = 0x16d806e3) :
    CheckedArrives p ⟨btcdRV64BinaryFastBase + 82, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 924 ∧ t.regs 5 = 0x16d806e3 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  rw [typ, hash]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, by repeat' first | constructor | exact typ⟩

end BtcLean.Impl.ISA.RV64.Execute
