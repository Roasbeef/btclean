import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Completing the selected output

  Checked claims:
  * The checked inactive barrier permits publishing the script pointer.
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

/-- Length and capacity precede the barrier check and final script pointer write. -/
theorem cloneOutputStore (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead (r 18) 32 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable (r 18) 32) (aligned : (r 18).toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (clear : DisjointRead (r 18) 32 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 542, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 582 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧ t.regs 10 = r 10 ∧ t.regs 18 = r 18 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (r 18 + 16) (r 20)) (r 18 + 24) (r 21))
        (r 18 + 8) (r 9)) := by
  rv_block mapped
  simp only [store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro step
  rv_block step
  simp only [store64]
  apply frameStore step safe write aligned (by decide) (by decide)
  intro more
  rv_block more
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 24 8 (by decide)).read_store,
    (clear.storeField 16 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block more
  simp only [store64]
  apply frameStore more safe write aligned (by decide) (by decide)
  intro saved
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
