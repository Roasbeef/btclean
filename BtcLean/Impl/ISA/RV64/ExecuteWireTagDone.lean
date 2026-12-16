import BtcLean.Impl.ISA.RV64.ExecuteWireTagSend

/-!
  # The RV64 method writer returns the error pair

  Checked claims:
  * The two words from the SHA call reach the callback through its saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The linked binary writer restores the callback frame and passes
through the two error words returned by the selected writer method. -/
theorem wireTagDone
    (mapped : Mapped btcdRV64BinaryWriteBase btcdRV64BinaryWrite m)
    (ex : TextAccess p btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64CalcSignatureHashFuncBase + 104) :
    CheckedArrives p ⟨btcdRV64BinaryWriteBase + 134, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashFuncBase + 104 ∧ t.regs 2 = r 2 + 208 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
