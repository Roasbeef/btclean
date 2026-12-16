import BtcLean.Impl.ISA.RV64.ExecuteWireDeferSend

/-!
  # The RV64 closure return

  Checked claims:
  * After the nonblocking send, the closure restores its actual link and caller stack.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The checked epilogue consumes the earlier link, restores 48 bytes
and leaves the entire caller memory untouched. -/
theorem wireDeferBack (link : Word)
    (mapped : Mapped btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer m)
    (ex : TextAccess p btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64TxEncodeDeferBase + 52, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
