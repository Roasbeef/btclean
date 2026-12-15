import BtcLean.Impl.ISA.RV64.ExecuteCloneActive

/-!
  # Publishing one input address

  Checked claims:
  * Only a checked in-range index reaches the actual pointer store.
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

/-- The original table length guards publication at the current index. -/
theorem clonePut (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (top : r 2 = sp) (read : Span p.readable sp 248) (aligned : sp.toNat % 8 = 0)
    (fit : (r 9).toNat < (readLE m (sp + 152) 8).toNat)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    {dst : Word} (addr : r 9 <<< 3 + readLE m (sp + 144) 8 = dst)
    (write : DataAccess p.writable dst 8)
    (safe : DisjointRead dst 8 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 410, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 234 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = readLE t.mem (sp + 240) 8 ∧
      t.regs 6 = r 6 + 8 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.regs 9 = r 9 + 1 ∧ t.regs 10 = r 10 ∧ t.mem = storeLE 8 m dst (r 11)) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fit)]
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), barrier, ?_⟩
  erw [disabled]
  rw [ite_eq_left (by decide)]
  rv_block mapped
  simp only [store64]
  rw [addr]
  refine ⟨write, ?_⟩
  have stored := mapped.afterStore 8 (r 11) safe
  rv_block stored 234
  simp only [top]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
