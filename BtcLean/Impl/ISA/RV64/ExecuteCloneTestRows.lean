import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # First output test after the fourth allocation

  Checked claims:
  * The two loads from the original message give the source pointer and length.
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

/-- The checked +476 continuation restores the caller, loads both counts
and reaches the output test at +502 with index zero. -/
theorem cloneTestRows (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    {tx : Word} (top : r 2 = sp) (read : Span p.readable sp 248) (aligned : sp.toNat % 8 = 0)
    (slot : readLE m (sp + 240) 8 = tx)
    (ptr : DataAccess p.readable (tx + 32) 8) (len : DataAccess p.readable (tx + 40) 8) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 476, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 502 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = readLE m (tx + 40) 8 ∧ t.regs 6 = readLE m (tx + 32) 8 ∧
      t.regs 7 = readLE m (sp + 32) 8 ∧ t.regs 8 = 0 ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top]
  rw [slot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ptr, len,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
