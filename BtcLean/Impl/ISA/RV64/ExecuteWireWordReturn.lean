import BtcLean.Impl.ISA.RV64.ExecuteWireWordCall

/-!
  # The RV64 outpoint and input returns

  Checked claims:
  * Each epilogue returns the measured error words to the saved caller.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- After sending the index, the helper restores its stack, reloads
the original link and forwards both error words. -/
theorem wireIndexReturn (link : Word)
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64WriteOutPointBufBase + 156, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 40 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

/-- After sending the sequence, the helper restores its stack, reloads
the original link and forwards both error words. -/
theorem wireSequenceReturn (link : Word)
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64WriteTxInBufBase + 180, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 80 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
