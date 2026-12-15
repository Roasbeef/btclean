import BtcLean.Impl.ISA.RV64.ExecuteCloneInputs

/-!
  # Requesting output records on RV64

  Checked claims:
  * The completed input loop reaches the output row request with the actual output count.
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


/-- Completion selects the next allocation. -/
theorem cloneAfter (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (count : DataAccess p.readable (r 5 + 40) 8)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) (done : r 9 = r 7) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 234, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧
      t.regs 1 = btcdRV64ShallowCopyTxBase + 476 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0x509b40 ∧ t.regs 11 = readLE m (r 5 + 40) 8 ∧
      t.regs 12 = readLE m (r 5 + 40) 8 ∧
      t.mem = storeLE 8 m (sp + 32) (readLE m (r 5 + 40) 8)) := by
  rv_block mapped
  rw [done, ite_eq_left (decide_eq_true (le_refl _))]
  rv_block mapped
  simp only [top, store64]
  refine ⟨count, ?_⟩
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
