import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Selecting an active output

  Checked claims:
  * An output pointer can be followed only inside the two bounds.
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

/-- A live output index selects the pointer through the original table. -/
theorem cloneOutputTest (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (active : (r 8).toInt < (r 5).toInt) (fits : (r 8).toNat < (r 7).toNat)
    (slot : DataAccess p.readable (r 6) 8)
    (first : DataAccess p.readable (readLE m (r 6) 8) 1) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 502, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 518 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧ t.regs 9 = readLE m (r 6) 8 ∧
      t.regs 10 = r 10 ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_right (by simpa using active)]
  rv_block mapped
  refine ⟨slot, first, ?_⟩
  rw [ite_eq_right (by simpa using fits)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
