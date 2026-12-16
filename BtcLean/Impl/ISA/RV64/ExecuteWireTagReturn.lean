import BtcLean.Impl.ISA.RV64.ExecuteWireTagCall

/-!
  # Returning from the RV64 method callback

  Checked claims:
  * A nil interface selects the checked successful epilogue and restores the driver.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- A successful BinaryWrite returns both nil words to the driver at the saved link. -/
theorem wireTagReturn (link : Word)
    (mapped : Mapped btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc m)
    (ex : TextAccess p btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) (ok : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashFuncBase + 104, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 64 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
