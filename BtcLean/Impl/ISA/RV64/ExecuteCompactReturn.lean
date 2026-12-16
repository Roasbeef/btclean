import BtcLean.Impl.ISA.RV64.ExecuteCompactCall

/-!
  # The RV64 CompactSize writer returns to its actual caller

  Checked claims:
  * Both returns read the link and restore the stack pointer.
  * The resulting pair comes from the dynamic writer response.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The selected epilogue reloads its caller from the live stack
word, returning both error words from the same receiver call. -/
theorem compactReturn (value link : Word)
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨compactLink value, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 40 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  unfold compactLink
  split
  all_goals
    rv_block mapped
    rw [saved]
    exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
