import BtcLean.Impl.ISA.RV64.NumberBlocks

/-!
  # The code of btcd's OP_WITHIN on RV64

  Checked claims:
  * The function for OP_WITHIN has the shape of a numeric opcode with the value
    of the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The code of OP_WITHIN. The numbers in the order of the pops are the upper
limit, the lower limit and the tested number. -/
theorem within_code (run : TextAccess p btcdRV64OpWithinBase btcdRV64OpWithin.size) :
    NumberCode p btcdRV64OpWithinBase btcdRV64OpWithin 3 58
      (fun got => boolNumber (got[1]! ≤ got[2]! ∧ got[2]! < got[0]!)) [106, 118] where
  start := by number_start btcdRV64OpWithin btcdRV64OpWithinBase 58 48
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_more btcdRV64OpWithin btcdRV64OpWithinBase 58 12 40
    · number_more btcdRV64OpWithin btcdRV64OpWithinBase 70 12 40
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · number_fail btcdRV64OpWithin btcdRV64OpWithinBase 58 108
    · number_fail btcdRV64OpWithin btcdRV64OpWithinBase 70 96
    · number_fail btcdRV64OpWithin btcdRV64OpWithinBase 82 84
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 2 := by omega
    obtain ⟨high, low, rfl⟩ := List.length_eq_two.mp length
    have first : readLE m (f + 32) 8 = BitVec.ofInt 64 high := values 0 (by decide)
    have next : readLE m (f + 24) 8 = BitVec.ofInt 64 low := values 1 (by decide)
    have one := small high (by simp)
    have two := small low (by simp)
    have three := small last (by simp)
    number_push btcdRV64OpWithin btcdRV64OpWithinBase 82 36 40
    frame_run mapped ex read read align [stack, next, top]
    by_cases under : last < low
    · rw [ite_eq_left (by
        rw [toInt_small (by omega), toInt_small (by omega)]; simpa using under)]
      rv_block mapped
      number_answer 118 (bool_false fun yes => absurd yes.1 (not_le.mpr under))
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using under)]
    rv_block mapped
    frame_run mapped ex read read align [stack, first, top]
    by_cases over : high ≤ last
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using over)]
      rv_block mapped
      number_answer 118 (bool_false fun yes => absurd yes.2 (not_lt.mpr over))
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using over)]
    rv_block mapped
    number_answer 106 (bool_true ⟨not_lt.mp under, not_le.mp over⟩)
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpWithin btcdRV64OpWithinBase 106 60
    · number_done btcdRV64OpWithin btcdRV64OpWithinBase 118 48
  even := by constructor <;> decide
  small := by
    intro got length small
    number_small

end BtcLean.Impl.ISA.RV64.Arithmetic
