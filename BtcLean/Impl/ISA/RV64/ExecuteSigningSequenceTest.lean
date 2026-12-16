import BtcLean.Impl.ISA.RV64.ExecuteSigningMode

/-!
  # The two legacy sequence tests

  Checked claims:
  * Both tests finish at equality or compare the current index with the selected one.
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

/-- Both sequence tests finish at the input-slice branch when the count is exhausted. -/
theorem signingSequenceExit (none : Bool)
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (done : r 6 = r 5) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + (if none then 754 else 702), r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 414 ∧ t.regs = r ∧ t.mem = m) := by
  cases none <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    rw [done, ite_eq_left (decide_eq_true (le_refl _))]
    exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- When the cursor is in range, only a different index enters the write path. -/
theorem signingSequenceChoose (none : Bool)
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (lt : (r 6).toInt < (r 5).toInt) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + (if none then 754 else 702), r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase +
        (if r 6 = r 9 then (if none then 752 else 700) else (if none then 762 else 710)) ∧
      t.regs = r ∧ t.mem = m) := by
  cases none <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    rw [ite_eq_right (by simpa using lt)]
    rv_block mapped
    refine ⟨_, .refl, ?_, rfl, rfl⟩
    by_cases same : r 6 = r 9 <;> simp [same]

end BtcLean.Impl.ISA.RV64.Execute
