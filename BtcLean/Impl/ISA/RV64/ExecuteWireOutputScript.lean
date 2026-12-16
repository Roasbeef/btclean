import BtcLean.Impl.ISA.RV64.ExecuteWireWordReturn

/-!
  # The RV64 output script arguments

  Checked claims:
  * The successful amount return leads to all three measured script words.
  * All eight prior arguments determine the writer and scratch again.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The output helper reloads the script triple from the active row
and enters the counted-byte writer with the original scratch. -/
theorem outputScriptCall {src : Word}
    (mapped : Mapped btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf m)
    (ex : TextAccess p btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (read : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (row : Span p.readable src 32) (align : src.toNat % 8 = 0)
    (top : r 2 = sp) (ok : r 11 = 0) (saved : readLE m (sp + 112) 8 = src) :
    CheckedArrives p ⟨btcdRV64WriteTxOutBufBase + 168, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarBytesBufBase ∧ t.regs 1 = btcdRV64WriteTxOutBufBase + 216 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (sp + 88) 8 ∧ t.regs 11 = readLE m (sp + 96) 8 ∧
      t.regs 12 = readLE m (sp + 104) 4 ∧
      t.regs 13 = readLE m (src + 8) 8 ∧ t.regs 14 = readLE m (src + 16) 8 ∧
      t.regs 15 = readLE m (src + 24) 8 ∧
      t.regs 16 = readLE m (sp + 120) 8 ∧ t.regs 17 = readLE m (sp + 128) 8 ∧
      t.regs 8 = readLE m (sp + 136) 8 ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, saved, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 3
    refine ⟨Spend.rvSlot row align (by decide) (by decide) (by decide), ?_⟩
  iterate 6
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
