import BtcLean.Impl.ISA.RV64.ExecuteWireDeferCall

/-!
  # The RV64 encoder returns both saved words

  Checked claims:
  * The checked return loads both earlier error words and pops its original 160-byte frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- After the deferred function returns, both saved error words
reach the callback through the encoder’s original link. -/
theorem wireDeferReturn (link : Word)
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (read : Span p.readable sp 160) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (saved : readLE m sp 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 220, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = sp + 160 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (sp + 72) 8 ∧ t.regs 11 = readLE m (sp + 80) 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [top, saved]
  refine ⟨?_, ?_, ⟨aligned, ?_⟩, even, by repeat' constructor⟩
  case refine_3 => simpa using read.field 0 8 (by decide)
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
