import BtcLean.Impl.ISA.RV64.ExecuteSigningBegin

/-!
  # The first signing input test

  Checked claims:
  * The loop uses the copied input count and the saved script and index.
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

/-- The method reloads the three script words and starts the input cursor at zero. -/
theorem signingCursor
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 224, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 242 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = readLE m (sp + 88) 8 ∧ t.regs 6 = readLE m (sp + 64) 8 ∧
      t.regs 7 = readLE m (sp + 136) 8 ∧ t.regs 8 = readLE m (sp + 56) 8 ∧
      t.regs 9 = readLE m (sp + 288) 8 ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨?_, ?_, ?_, ?_, ?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
