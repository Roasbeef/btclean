import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Returning the transaction in argument registers

  Checked claims:
  * The eight data fields and the link are read from the helper frame.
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

/-- The eight data fields and the link are read from the helper frame. -/
theorem cloneDeliverExit (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (top : r 2 = sp) (read : Span p.readable sp 248) (align : sp.toNat % 8 = 0)
    (link : readLE m sp 8 = btcdRV64CalcSignatureHashBase + 136) :
    RunToRet (some p) ⟨btcdRV64ShallowCopyTxBase + 700, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 136 ∧ t.regs 2 = sp + 232 ∧
      t.regs 27 = r 27 ∧
      t.regs 10 = ((readLE m (sp + 72) 4).truncate 32).signExtend 64 ∧
      t.regs 11 = readLE m (sp + 80) 8 ∧
      t.regs 12 = readLE m (sp + 88) 8 ∧ t.regs 13 = readLE m (sp + 96) 8 ∧
      t.regs 14 = readLE m (sp + 104) 8 ∧ t.regs 15 = readLE m (sp + 112) 8 ∧
      t.regs 16 = readLE m (sp + 120) 8 ∧ t.regs 17 = readLE m (sp + 128) 4 ∧
      t.mem = m) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ShallowCopyTxBase
      btcdRV64ShallowCopyTx.size) := Need.some.mpr ex
  rv_block mapped
  simp only [top, link]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨align, ?_⟩, ?_⟩
  iterate 8 exact Spend.rvSlot read align (by decide) (by decide) (by decide)
  · simpa using read.field 0 8 (by decide)
  decide

end BtcLean.Impl.ISA.RV64.Execute
