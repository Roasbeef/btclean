import BtcLean.Impl.ISA.RV64.ExecuteWireWordStore

/-!
  # The RV64 input word reads

  Checked claims:
  * The unsigned fields and full saved capacities supply both sets of four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- A successful prior return and a fitting capacity lead to the
four lanes of the index word measured from the saved input. -/
theorem wireIndexRead {src dst : Word} {v : BitVec 32}
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (read : Span p.readable sp 104) (aligned : sp.toNat % 8 = 0)
    (access : DataAccess p.readable (src + 32) 4)
    (top : r 2 = sp) (ok : r 11 = 0)
    (capacity : readLE m (sp + 96) 8 = 8)
    (row : readLE m (sp + 72) 8 = src)
    (buffer : readLE m (sp + 80) 8 = dst)
    (value : (readLE m (src + 32) 4).truncate 32 = v) :
    CheckedArrives p ⟨btcdRV64WriteOutPointBufBase + 92, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteOutPointBufBase + 124 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 8 ∧ t.regs 11 = dst ∧ WireParts t.regs v ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, capacity, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped 124
  simp only [top, row, buffer, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, rfl,
    top, rfl, rfl, rfl, ?_, rfl⟩
  unfold WireParts
  simp only [put, ↓reduceIte, Nat.reduceEqDiff]
  rw [← value]
  bv_decide

/-- A successful prior return and a fitting capacity lead to the
four lanes of the sequence word measured from the saved input. -/
theorem wireSequenceRead {src dst : Word} {v : BitVec 32}
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (access : DataAccess p.readable (src + 88) 4)
    (top : r 2 = sp) (ok : r 10 = 0)
    (capacity : readLE m (sp + 136) 8 = 8)
    (row : readLE m (sp + 112) 8 = src)
    (buffer : readLE m (sp + 120) 8 = dst)
    (value : (readLE m (src + 88) 4).truncate 32 = v) :
    CheckedArrives p ⟨btcdRV64WriteTxInBufBase + 116, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteTxInBufBase + 148 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 8 ∧ t.regs 11 = dst ∧ WireParts t.regs v ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, capacity, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped 148
  simp only [top, row, buffer, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, rfl,
    top, rfl, rfl, rfl, ?_, rfl⟩
  unfold WireParts
  simp only [put, ↓reduceIte, Nat.reduceEqDiff]
  rw [← value]
  bv_decide

end BtcLean.Impl.ISA.RV64.Execute
