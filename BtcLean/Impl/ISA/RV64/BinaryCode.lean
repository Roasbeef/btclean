import BtcLean.Impl.ISA.RV64.NumberBlocks

/-!
  # The code of btcd's sums and boolean opcodes on RV64

  Checked claims:
  * The functions for OP_ADD, OP_SUB, OP_BOOLAND and OP_BOOLOR have the shape
    of a numeric opcode with the value of the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The code of OP_ADD. -/
theorem add_code (run : TextAccess p btcdRV64OpAddBase btcdRV64OpAdd.size) :
    NumberCode p btcdRV64OpAddBase btcdRV64OpAdd 2 60
      (fun got => (fun a b : Int => a + b) got[1]! got[0]!) [102] where
  start := by number_start btcdRV64OpAdd btcdRV64OpAddBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpAdd btcdRV64OpAddBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpAdd btcdRV64OpAddBase 60 70
    · number_fail btcdRV64OpAdd btcdRV64OpAddBase 72 58
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpAdd btcdRV64OpAddBase 72 30 32
    number_answer 102 (by
      change readLE m (f + 24) 8 + r 10 = BitVec.ofInt 64 (last + b)
      rw [first, top, ← BitVec.ofInt_add, Int.add_comm])
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64OpAdd btcdRV64OpAddBase 102 28
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_SUB. -/
theorem sub_code (run : TextAccess p btcdRV64OpSubBase btcdRV64OpSub.size) :
    NumberCode p btcdRV64OpSubBase btcdRV64OpSub 2 60
      (fun got => (fun a b : Int => a - b) got[1]! got[0]!) [102] where
  start := by number_start btcdRV64OpSub btcdRV64OpSubBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpSub btcdRV64OpSubBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpSub btcdRV64OpSubBase 60 70
    · number_fail btcdRV64OpSub btcdRV64OpSubBase 72 58
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpSub btcdRV64OpSubBase 72 30 32
    number_answer 102 (by
      change r 10 - readLE m (f + 24) 8 = BitVec.ofInt 64 (last - b)
      rw [first, top, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.sub_eq_add_neg])
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64OpSub btcdRV64OpSubBase 102 28
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_BOOLAND. -/
theorem boolAnd_code (run : TextAccess p btcdRV64OpBoolAndBase btcdRV64OpBoolAnd.size) :
    NumberCode p btcdRV64OpBoolAndBase btcdRV64OpBoolAnd 2 60
      (fun got => (fun a b : Int => boolNumber (a ≠ 0 ∧ b ≠ 0)) got[1]! got[0]!) [94, 106] where
  start := by number_start btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 60 88
    · number_fail btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 72 76
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 72 34 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases zero : b = 0
    · rw [ite_eq_left (by simpa using (zero_small low).mpr zero)]
      rv_block mapped
      number_answer 106 (bool_false fun yes => yes.2 zero)
    rw [ite_eq_right (by simpa using mt (zero_small low).mp zero)]
    rv_block mapped
    rw [top]
    by_cases none : last = 0
    · rw [ite_eq_left (by simpa using (zero_small high).mpr none)]
      rv_block mapped
      number_answer 106 (bool_false fun yes => yes.1 none)
    rw [ite_eq_right (by simpa using mt (zero_small high).mp none)]
    rv_block mapped
    number_answer 94 (bool_true ⟨none, zero⟩)
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 94 54
    · number_done btcdRV64OpBoolAnd btcdRV64OpBoolAndBase 106 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

/-- The code of OP_BOOLOR. -/
theorem boolOr_code (run : TextAccess p btcdRV64OpBoolOrBase btcdRV64OpBoolOr.size) :
    NumberCode p btcdRV64OpBoolOrBase btcdRV64OpBoolOr 2 60
      (fun got => (fun a b : Int => boolNumber (a ≠ 0 ∨ b ≠ 0)) got[1]! got[0]!) [94, 106] where
  start := by number_start btcdRV64OpBoolOr btcdRV64OpBoolOrBase 60 40
  more := by
    intro k r m f self lt image stack fine own read write align
    obtain rfl : k = 0 := by omega
    number_more btcdRV64OpBoolOr btcdRV64OpBoolOrBase 60 12 32
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · number_fail btcdRV64OpBoolOr btcdRV64OpBoolOrBase 60 88
    · number_fail btcdRV64OpBoolOr btcdRV64OpBoolOrBase 72 76
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 1 := by omega
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp length
    have first : readLE m (f + 24) 8 = BitVec.ofInt 64 b := values 0 (by decide)
    have low := small b (by simp)
    have high := small last (by simp)
    number_push btcdRV64OpBoolOr btcdRV64OpBoolOrBase 72 34 32
    frame_run mapped ex read read align [stack, first, top]
    by_cases zero : b = 0
    · rw [ite_eq_right (by simpa using (zero_small low).mpr zero)]
      rv_block mapped
      rw [top]
      by_cases none : last = 0
      · rw [ite_eq_left (by simpa using (zero_small high).mpr none)]
        rv_block mapped
        number_answer 106 (bool_false (not_or.mpr ⟨not_not_intro none, not_not_intro zero⟩))
      rw [ite_eq_right (by simpa using mt (zero_small high).mp none)]
      rv_block mapped
      number_answer 94 (bool_true (.inl none))
    rw [ite_eq_left (by simpa using mt (zero_small low).mp zero)]
    rv_block mapped
    number_answer 94 (bool_true (.inr zero))
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpBoolOr btcdRV64OpBoolOrBase 94 54
    · number_done btcdRV64OpBoolOr btcdRV64OpBoolOrBase 106 42
  even := by constructor <;> decide
  small := by
    intro got length small
    have one := small got[0]! (by simp [length])
    have two := small got[1]! (by simp [length])
    number_small

end BtcLean.Impl.ISA.RV64.Arithmetic
