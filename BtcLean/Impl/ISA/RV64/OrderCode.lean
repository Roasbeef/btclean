import BtcLean.Impl.ISA.RV64.NumberBlocks

/-!
  # The code of btcd's other comparisons on RV64

  Checked claims:
  * The functions for OP_LESSTHANOREQUAL, OP_GREATERTHANOREQUAL, OP_MIN and
    OP_MAX have the shape of a numeric opcode with the value of the Script
    rule.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The code of OP_LESSTHANOREQUAL. -/
theorem lessThanOrEqual_code
    (run : TextAccess p btcdRV64OpLessThanOrEqualBase btcdRV64OpLessThanOrEqual.size) :
    NumberCode p btcdRV64OpLessThanOrEqualBase btcdRV64OpLessThanOrEqual 2 60
      (fun got => (fun a b : Int => boolNumber (a ≤ b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 60 84
    · number_fail btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : b < last
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (bool_false (not_le.mpr order))
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (bool_true (not_lt.mp order))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 90 54
    · number_done btcdRV64OpLessThanOrEqual btcdRV64OpLessThanOrEqualBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_GREATERTHANOREQUAL. -/
theorem greaterThanOrEqual_code
    (run : TextAccess p btcdRV64OpGreaterThanOrEqualBase btcdRV64OpGreaterThanOrEqual.size) :
    NumberCode p btcdRV64OpGreaterThanOrEqualBase btcdRV64OpGreaterThanOrEqual 2 60
      (fun got => (fun a b : Int => boolNumber (a ≥ b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 60 84
    · number_fail btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : last < b
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (bool_false (not_le.mpr order))
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (bool_true (not_lt.mp order))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 90 54
    · number_done btcdRV64OpGreaterThanOrEqual btcdRV64OpGreaterThanOrEqualBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_MIN. -/
theorem min_code (run : TextAccess p btcdRV64OpMinBase btcdRV64OpMin.size) :
    NumberCode p btcdRV64OpMinBase btcdRV64OpMin 2 60
      (fun got => (fun a b : Int => if a < b then a else b) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpMin btcdRV64OpMinBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpMin btcdRV64OpMinBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpMin btcdRV64OpMinBase 60 84
    · number_fail btcdRV64OpMin btcdRV64OpMinBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpMin btcdRV64OpMinBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : b ≤ last
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (congrArg (BitVec.ofInt 64) (ite_eq_right (not_lt.mpr order)).symm)
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (top.trans (congrArg _ (ite_eq_left (not_le.mp order)).symm))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpMin btcdRV64OpMinBase 90 54
    · number_done btcdRV64OpMin btcdRV64OpMinBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_MAX. -/
theorem max_code (run : TextAccess p btcdRV64OpMaxBase btcdRV64OpMax.size) :
    NumberCode p btcdRV64OpMaxBase btcdRV64OpMax 2 60
      (fun got => (fun a b : Int => if a > b then a else b) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpMax btcdRV64OpMaxBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpMax btcdRV64OpMaxBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpMax btcdRV64OpMaxBase 60 84
    · number_fail btcdRV64OpMax btcdRV64OpMaxBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpMax btcdRV64OpMaxBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : last ≤ b
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (congrArg (BitVec.ofInt 64) (ite_eq_right (not_lt.mpr order)).symm)
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (top.trans (congrArg _ (ite_eq_left (not_le.mp order)).symm))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpMax btcdRV64OpMaxBase 90 54
    · number_done btcdRV64OpMax btcdRV64OpMaxBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

end BtcLean.Impl.ISA.RV64.Arithmetic
