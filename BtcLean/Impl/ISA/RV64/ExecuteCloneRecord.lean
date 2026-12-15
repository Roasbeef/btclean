import BtcLean.Impl.ISA.RV64.ExecuteCloneWords

/-!
  # The twelve-word input record copy

  Checked claims:
  * All 96 bytes are transferred in order before pointer publication.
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

variable {src dst : Word}

/-- A full input record is copied without changing the loop bounds or cursor. -/
theorem cloneRecord (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead dst 96 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (read : Span p.readable src 96) (write : Span p.writable dst 96)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (fromPtr : r 12 = src) (toPtr : r 11 = dst) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 314, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 410 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧ t.regs 11 = dst ∧
      t.mem = copyVerifier m src dst 12) := by
  have img : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
      (copyVerifier m src dst 0) := mapped
  iterate 12
    rv_block img
    simp only [fromPtr, toPtr, store64]
    apply cloneWord img safe read write a b (by first | rfl | simp [word])
      (by first | rfl | simp [word]) (by decide)
    intro img
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, toPtr, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
