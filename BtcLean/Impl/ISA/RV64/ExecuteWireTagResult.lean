import BtcLean.Impl.ISA.RV64.ExecuteWireTagSize

/-!
  # The checked RV64 UInt32 size reply

  Checked claims:
  * The size helper returns four and a nil byte slice to the original +72 continuation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The UInt32 branch returns four and no existing byte buffer. -/
theorem wireTagResult
    (mapped : Mapped btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize m)
    (ex : TextAccess p btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize.size)
    (link : r 1 = btcdRV64BinaryWriteBase + 72) :
    CheckedArrives p ⟨btcdRV64BinaryDataSizeBase + 1074, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryWriteBase + 72 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 4 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.regs 13 = 0 ∧ t.mem = m) := by
  rv_block mapped
  rw [link]
  exact ⟨by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
