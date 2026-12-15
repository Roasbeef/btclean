import BtcLean.Impl.ISA.RV64.ExecuteCloneStart

/-!
  # The input pointer table requested by shallowCopyTx on RV64

  Checked claims:
  * The first allocation uses the input count from the original transaction.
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

/-- The input request uses the original input length for both size and capacity. -/
theorem cloneReserve (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (read : DataAccess p.readable (r 10 + 16) 8) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧
      t.regs 1 = btcdRV64ShallowCopyTxBase + 90 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0x4c1240 ∧ t.regs 11 = readLE m (r 10 + 16) 8 ∧
      t.regs 12 = readLE m (r 10 + 16) 8 ∧
      t.mem = storeLE 8 m (sp + 64) (readLE m (r 10 + 16) 8)) := by
  rv_block mapped
  simp only [top, store64]
  refine ⟨read, ?_⟩
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
