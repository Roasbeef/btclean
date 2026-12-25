import BtcLean.Impl.ISA.RV64.NumberBlocks

/-!
  # The code of btcd's strict comparisons on RV64

  Checked claims:
  * The functions for OP_NUMEQUAL, OP_NUMNOTEQUAL, OP_LESSTHAN and
    OP_GREATERTHAN have the shape of a numeric opcode with the value of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The code of OP_NUMEQUAL. -/
theorem numEqual_code (run : TextAccess p btcdRV64OpNumEqualBase btcdRV64OpNumEqual.size) :
    NumberCode p btcdRV64OpNumEqualBase btcdRV64OpNumEqual 2 60
      (fun got => (fun a b : Int => boolNumber (a = b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpNumEqual btcdRV64OpNumEqualBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpNumEqual btcdRV64OpNumEqualBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpNumEqual btcdRV64OpNumEqualBase 60 84
    · number_fail btcdRV64OpNumEqual btcdRV64OpNumEqualBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpNumEqual btcdRV64OpNumEqualBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : b ≠ last
    · rw [ite_eq_left (by simpa [ofInt_small low high] using order)]
      rv_block mapped
      number_answer 102 (bool_false order.symm)
    · rw [ite_eq_right (by simpa [ofInt_small low high] using order)]
      rv_block mapped
      number_answer 90 (bool_true (not_not.mp order).symm)
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpNumEqual btcdRV64OpNumEqualBase 90 54
    · number_done btcdRV64OpNumEqual btcdRV64OpNumEqualBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_NUMNOTEQUAL. -/
theorem numNotEqual_code (run : TextAccess p btcdRV64OpNumNotEqualBase btcdRV64OpNumNotEqual.size) :
    NumberCode p btcdRV64OpNumNotEqualBase btcdRV64OpNumNotEqual 2 60
      (fun got => (fun a b : Int => boolNumber (a ≠ b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 60 84
    · number_fail btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : b = last
    · rw [ite_eq_left (by simpa [ofInt_small low high] using order)]
      rv_block mapped
      number_answer 102 (bool_false (not_not_intro order.symm))
    · rw [ite_eq_right (by simpa [ofInt_small low high] using order)]
      rv_block mapped
      number_answer 90 (bool_true (Ne.symm order))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 90 54
    · number_done btcdRV64OpNumNotEqual btcdRV64OpNumNotEqualBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_LESSTHAN. -/
theorem lessThan_code (run : TextAccess p btcdRV64OpLessThanBase btcdRV64OpLessThan.size) :
    NumberCode p btcdRV64OpLessThanBase btcdRV64OpLessThan 2 60
      (fun got => (fun a b : Int => boolNumber (a < b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpLessThan btcdRV64OpLessThanBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpLessThan btcdRV64OpLessThanBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpLessThan btcdRV64OpLessThanBase 60 84
    · number_fail btcdRV64OpLessThan btcdRV64OpLessThanBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpLessThan btcdRV64OpLessThanBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : b ≤ last
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (bool_false (not_lt.mpr order))
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (bool_true (not_le.mp order))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpLessThan btcdRV64OpLessThanBase 90 54
    · number_done btcdRV64OpLessThan btcdRV64OpLessThanBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_GREATERTHAN. -/
theorem greaterThan_code (run : TextAccess p btcdRV64OpGreaterThanBase btcdRV64OpGreaterThan.size) :
    NumberCode p btcdRV64OpGreaterThanBase btcdRV64OpGreaterThan 2 60
      (fun got => (fun a b : Int => boolNumber (a > b)) got[1]! got[0]!) [90, 102] where
  start := by number_start btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 60 84
    · number_fail btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 72 72
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 72 30 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases order : last ≤ b
    · rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 102 (bool_false (not_lt.mpr order))
    · rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; simpa using order)]
      rv_block mapped
      number_answer 90 (bool_true (not_le.mp order))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 90 54
    · number_done btcdRV64OpGreaterThan btcdRV64OpGreaterThanBase 102 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

end BtcLean.Impl.ISA.RV64.Arithmetic
