import BtcLean.Impl.ISA.RV64.ExecuteCloneInputs

/-!
  # Entering the input copy loop on RV64

  Checked claims:
  * The helper sets the cursor to zero and retains both sizes.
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


/-- Both source fields and the allocated pointer are live at the loop test. -/
theorem cloneLoop {tx : Word}
    (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (read : Span p.readable sp 248)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (slot : readLE m (sp + 240) 8 = tx)
    (ptr : DataAccess p.readable (tx + 8) 8) (len : DataAccess p.readable (tx + 16) 8)
    (first : DisjointRead (sp + 224) 8 (tx + 8) 8)
    (second : DisjointRead (sp + 224) 8 (tx + 16) 8) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 202, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 234 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = tx ∧ t.regs 6 = readLE m (tx + 8) 8 ∧ t.regs 7 = readLE m (tx + 16) 8 ∧
      t.regs 8 = readLE m (sp + 40) 8 ∧ t.regs 9 = 0 ∧ t.regs 10 = r 10 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 224) (r 10)) (sp + 64) (readLE m (tx + 16) 8)) := by
  rv_block mapped
  simp only [top, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro next
  rv_block next
  simp (disch := decide) only [top, store64, DisjointRead.read_field]
  rw [slot, DisjointRead.read_store first, DisjointRead.read_store second]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ptr, len, ?_⟩
  apply frameStore next safe write aligned (by decide) (by decide)
  intro image
  rv_block image
  simp (disch := decide) only [top, DisjointRead.read_field]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
