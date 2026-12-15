import BtcLean.Impl.ISA.RV64.ExecuteSigningTest

/-!
  # Testing the signing index

  Checked claims:
  * The actual cursor and selected index choose the script branch.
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

/-- An active input takes the script installation branch only at the chosen index. -/
theorem signingActive
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (lt : (r 10).toInt < (r 5).toInt) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 242, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + (if r 10 = r 9 then 250 else 306) ∧
      t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_right (by simpa using lt)]
  rv_block mapped
  refine ⟨_, .refl, ?_, rfl, rfl⟩
  by_cases same : r 10 = r 9 <;> simp [same, bne_iff_ne]

end BtcLean.Impl.ISA.RV64.Execute
