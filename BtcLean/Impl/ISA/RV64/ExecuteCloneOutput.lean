import BtcLean.Impl.ISA.RV64.ExecuteCloneReserve

/-!
  # Reserving the output pointer table on RV64

  Checked claims:
  * The helper reads the output count of the same transaction.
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

/-- The saved transaction pointer provides the second length. -/
theorem cloneOutput {tx : Word}
    (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (read : Span p.readable sp 248)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (slot : readLE m (sp + 240) 8 = tx) (field : DataAccess p.readable (tx + 40) 8)
    (apart : DisjointRead (sp + 224) 8 (tx + 40) 8) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧
      t.regs 1 = btcdRV64ShallowCopyTxBase + 114 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0x4c12a0 ∧ t.regs 11 = readLE m (tx + 40) 8 ∧
      t.regs 12 = readLE m (tx + 40) 8 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 224) (r 10)) (sp + 56) (readLE m (tx + 40) 8)) := by
  rv_block mapped
  simp only [top, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  simp (disch := decide) only [top, DisjointRead.read_field, slot, store64]
  rw [DisjointRead.read_store apart]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), field, ?_⟩
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro next
  rv_block next
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩
end BtcLean.Impl.ISA.RV64.Execute
