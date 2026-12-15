import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Exhausting the output array

  Checked claims:
  * An exhausted cursor takes the checked branch without a table access.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Equality of the actual bound and cursor reaches +628 unchanged. -/
theorem cloneOutputDone (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (done : r 8 = r 5) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 502, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 628 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [done, ite_eq_left (decide_eq_true (le_refl _))]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
