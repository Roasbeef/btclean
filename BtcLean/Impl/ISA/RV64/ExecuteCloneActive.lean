import BtcLean.Impl.ISA.RV64.ExecuteCloneAfter

/-!
  # Reading the next input pointer

  Checked claims:
  * Each active input index reaches the corresponding source record.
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

/-- The first bounds check uses the signed input length. -/
theorem cloneActive (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (active : (r 9).toInt < (r 7).toInt)
    (fits : (r 9).toNat < (r 8).toNat) (slot : DataAccess p.readable (r 6) 8)
    (first : DataAccess p.readable (readLE m (r 6) 8) 1)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 234, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 314 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = r 10 + 96 * r 9 ∧ t.regs 12 = readLE m (r 6) 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_right (by simpa using active)]
  rv_block mapped
  refine ⟨slot, first, ?_⟩
  rw [ite_eq_right (by simpa using fits)]
  rv_block mapped
  refine ⟨barrier, ?_⟩
  erw [disabled]
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
