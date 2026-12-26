import BtcLean.Impl.ISA.X86.NumericBlocks

/-!
  # The code of btcd's OP_WITHIN on x86-64

  Checked claims:
  * The function for OP_WITHIN has the shape of a numeric opcode with three
    numbers and the value of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- The code of OP_WITHIN. -/
theorem within_code (code : Linked p I start (btcdAMD64OpWithinBase, btcdAMD64OpWithin))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpWithinBase 3
      (fun got => boolNumber (got[1]! ≤ got[2]! ∧ got[2]! < got[0]!)) [117, 133] where
  opens := by numeric_opens user code 48 40 32
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    match got, lt with
    | [], _ => numeric_keeps user code h deep run fine top 24 32 v stk
    | [b], _ =>
      refine arrives_mono (mid := fun u => ∃ m,
        Kept p H (layout 3) sp g depth I start first
          ((16, 8, BitVec.ofInt 64 v) :: words 3 link stk [b]) cost m ∧
        Enters btcdAMD64StackPopIntBase (btcdAMD64OpWithinBase + word 77) sp g m u ∧
        u.regs 0 = stk) ?_ fun u ⟨m, k, rest⟩ => ⟨m, k.forget (by simp [slots]; tauto), rest⟩
      numeric_keeps user code h deep run fine top 16 32 v stk
  fail := by numeric_fails user code 48 40
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp (show got.length = 2 by omega)
    have low := small b (by simp)
    have middle := small c (by simp)
    have high := small last (by simp)
    numeric_text code h text run
    rw [show [b, c].length = 2 from rfl]
    go_step text run [fine]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have self := known% h 32 8 stk
    have one := known% h 24 8 (BitVec.ofInt 64 b)
    have two := known% h 16 8 (BitVec.ofInt 64 c)
    go_step text run [top, self, one, two]
    refine ⟨h.get user 16 8 (by decide), ?_⟩
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases under : last < c
    · rw [ite_eq_left (by simpa using under)]
      go_step text run [self]
      numeric_answer user h deep run 32 133 (bool_false fun both => not_lt.mpr both.1 under)
    rw [ite_eq_right (by simpa using under)]
    go_step text run [one, top]
    refine ⟨h.get user 24 8 (by decide), ?_⟩
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases over : b ≤ last
    · rw [ite_eq_left (by simpa using over)]
      go_step text run [self]
      numeric_answer user h deep run 32 133 (bool_false fun both => not_lt.mpr over both.2)
    rw [ite_eq_right (by simpa using over)]
    go_step text run [self]
    numeric_answer user h deep run 32 117 (bool_true ⟨not_lt.mp under, not_le.mp over⟩)
  done := by numeric_done user code 48 40
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    split <;> decide

end BtcLean.Impl.ISA.X86.Numeric
