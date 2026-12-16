import BtcLean.Impl.ISA.RV64.ExecuteWireTagBytes

/-!
  # Returning from the RV64 byte-order method

  Checked claims:
  * The actual method returns to its measured fast-encoder continuation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The last byte precedes the checked return using the saved method link. -/
theorem wireTagBack
    (mapped : Mapped btcdRV64PutUint32Base btcdRV64PutUint32 m)
    (ex : TextAccess p btcdRV64PutUint32Base btcdRV64PutUint32.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64BinaryFastBase + 1288) :
    CheckedArrives p ⟨btcdRV64PutUint32Base + 86, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase + 1288 ∧ t.regs 2 = r 2 + 8 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
