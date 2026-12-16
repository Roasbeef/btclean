import BtcLean.Impl.ISA.RV64.ExecuteSigningEdit

/-!
  # Testing the SINGLE output prefix

  Checked claims:
  * The checked test visits a position strictly before the selected index.
  * At equality it starts the second input pass without reading another output.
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

/-- A strictly earlier output enters the length check. -/
theorem signingBlankActive
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (lt : (r 5).toInt < (r 9).toInt) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 614, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 618 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_right (by simpa using lt)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- At equality the actual count reload and zero cursor start sequence editing. -/
theorem signingBlankExit
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (eq : r 5 = r 9) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 614, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 702 ∧ t.regs 2 = sp ∧
      t.regs 5 = readLE m (sp + 88) 8 ∧ t.regs 6 = 0 ∧ t.regs 9 = r 9 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [eq, ite_eq_left (decide_eq_true (le_refl _))]
  rv_block mapped
  simp only [top]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
