import BtcLean.Impl.ISA.RV64.ExecuteWirePayload

/-!
  # Returning from the RV64 payload writer

  Checked claims:
  * The method restores the original caller and returns both error words.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The counted-byte helper returns both error words to its own
saved input continuation after the payload write. -/
theorem variableReturn (link : Word)
    (mapped : Mapped btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf m)
    (ex : TextAccess p btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64WriteVarBytesBufBase + 116, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 64 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
