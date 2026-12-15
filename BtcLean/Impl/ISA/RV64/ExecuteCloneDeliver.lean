import BtcLean.Impl.ISA.RV64.ExecuteCloneWords

/-!
  # Transferring the local transaction header

  Checked claims:
  * The eight local words move to the return area through checked loads and stores.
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

/-- The eight local words move to the return area through checked loads and stores. -/
theorem cloneDeliver (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (top : r 2 = sp)
    (safe : DisjointRead (sp + 72) 64 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (read : Span p.readable (sp + 136) 64) (write : Span p.writable (sp + 72) 64)
    (a : (sp + 136).toNat % 8 = 0) (b : (sp + 72).toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 628, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 700 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = copyVerifier m (sp + 136) (sp + 72) 8) := by
  have img : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
      (copyVerifier m (sp + 136) (sp + 72) 0) := mapped
  rv_block img
  simp only [top, store64]
  apply cloneWord img safe read write a b (by simp [word]) (by simp [word]) (by decide)
  intro img
  iterate 7
    rv_block img
    simp only [store64]
    apply cloneWord img safe read write a b
      (by simp [BitVec.add_assoc, word]) (by simp [BitVec.add_assoc, word]) (by decide)
    intro img
  exact ⟨_, .refl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
