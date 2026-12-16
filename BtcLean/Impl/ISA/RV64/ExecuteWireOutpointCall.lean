import BtcLean.Impl.ISA.RV64.ExecuteWireOutpointStart

/-!
  # The RV64 call to the outpoint serializer

  Checked claims:
  * An actual byte load checks the current row.
  * All eight arguments reach the outpoint writer and x1 holds the input continuation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The nil check reads the first byte of the input row and the linked
call passes the in-place outpoint to its writer. -/
theorem inputOutpoint
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (read : DataAccess p.readable (r 14) 1) :
    CheckedArrives p ⟨btcdRV64WriteTxInBufBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteOutPointBufBase ∧ t.regs 1 = btcdRV64WriteTxInBufBase + 80 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.regs 17 = r 17 ∧
      t.mem = m) := by
  rv_block mapped
  exact ⟨read, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
