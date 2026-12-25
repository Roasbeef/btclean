import BtcLean.Impl.ISA.RV64.NumberBlocks

/-!
  # The code of btcd's opcodes with one number on RV64

  Checked claims:
  * The functions for OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT and
    OP_0NOTEQUAL have the shape of a numeric opcode with the value of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The code of OP_1ADD. -/
theorem oneAdd_code (run : TextAccess p btcdRV64Op1AddBase btcdRV64Op1Add.size) :
    NumberCode p btcdRV64Op1AddBase btcdRV64Op1Add 1 58 (fun got => got[0]! + 1) [84] where
  start := by number_start btcdRV64Op1Add btcdRV64Op1AddBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64Op1Add btcdRV64Op1AddBase 58 38
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64Op1Add btcdRV64Op1AddBase 58 26 24
    number_answer 84 ((congrArg (· + (1 : Word)) top).trans (BitVec.ofInt_add last 1).symm)
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64Op1Add btcdRV64Op1AddBase 84 12
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

/-- The code of OP_1SUB. -/
theorem oneSub_code (run : TextAccess p btcdRV64Op1SubBase btcdRV64Op1Sub.size) :
    NumberCode p btcdRV64Op1SubBase btcdRV64Op1Sub 1 58 (fun got => got[0]! - 1) [84] where
  start := by number_start btcdRV64Op1Sub btcdRV64Op1SubBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64Op1Sub btcdRV64Op1SubBase 58 38
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64Op1Sub btcdRV64Op1SubBase 58 26 24
    number_answer 84 (by
      change r 10 + BitVec.ofInt 64 (-1) = BitVec.ofInt 64 (last - 1)
      rw [top, ← BitVec.ofInt_add, Int.sub_eq_add_neg])
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64Op1Sub btcdRV64Op1SubBase 84 12
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

/-- The code of OP_NEGATE. -/
theorem negate_code (run : TextAccess p btcdRV64OpNegateBase btcdRV64OpNegate.size) :
    NumberCode p btcdRV64OpNegateBase btcdRV64OpNegate 1 58 (fun got => -got[0]!) [84] where
  start := by number_start btcdRV64OpNegate btcdRV64OpNegateBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64OpNegate btcdRV64OpNegateBase 58 38
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64OpNegate btcdRV64OpNegateBase 58 26 24
    number_answer 84 (by
      change 0#64 - r 10 = BitVec.ofInt 64 (-last)
      rw [top, BitVec.zero_sub, BitVec.ofInt_neg])
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64OpNegate btcdRV64OpNegateBase 84 12
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

/-- The code of OP_ABS. -/
theorem abs_code (run : TextAccess p btcdRV64OpAbsBase btcdRV64OpAbs.size) :
    NumberCode p btcdRV64OpAbsBase btcdRV64OpAbs 1 58 (fun got => |got[0]!|) [78] where
  start := by number_start btcdRV64OpAbs btcdRV64OpAbsBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64OpAbs btcdRV64OpAbsBase 58 44
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64OpAbs btcdRV64OpAbsBase 58 20 24
    have low := small last (by simp)
    by_cases sign : 0 ≤ last
    · rw [ite_eq_left (by rw [top, toInt_small (by omega)]; simpa using sign)]
      rv_block mapped
      number_answer 78 (top.trans (congrArg _ (abs_of_nonneg sign).symm))
    · rw [ite_eq_right (by rw [top, toInt_small (by omega)]; simpa using sign)]
      rv_block mapped
      number_answer 78 (by
        change 0#64 - r 10 = BitVec.ofInt 64 |last|
        rw [top, BitVec.zero_sub, ← BitVec.ofInt_neg, abs_of_neg (by omega)])
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64OpAbs btcdRV64OpAbsBase 78 24
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

/-- The code of OP_NOT. -/
theorem not_code (run : TextAccess p btcdRV64OpNotBase btcdRV64OpNot.size) :
    NumberCode p btcdRV64OpNotBase btcdRV64OpNot 1 58
      (fun got => boolNumber (got[0]! = 0)) [74, 86] where
  start := by number_start btcdRV64OpNot btcdRV64OpNotBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64OpNot btcdRV64OpNotBase 58 52
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64OpNot btcdRV64OpNotBase 58 28 24
    have low := small last (by simp)
    by_cases zero : last = 0
    · rw [ite_eq_right (by rw [top]; simpa using (zero_small low).mpr zero)]
      rv_block mapped
      number_answer 74 (bool_true zero)
    · rw [ite_eq_left (by rw [top]; simpa using mt (zero_small low).mp zero)]
      rv_block mapped
      number_answer 86 (bool_false zero)
  done := by
    intro e r m f link mem image stack home even read
    rcases List.mem_pair.mp mem with rfl | rfl
    · number_done btcdRV64OpNot btcdRV64OpNotBase 74 36
    · number_done btcdRV64OpNot btcdRV64OpNotBase 86 24
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

/-- The code of OP_0NOTEQUAL. -/
theorem notEqual_code (run : TextAccess p btcdRV64Op0NotEqualBase btcdRV64Op0NotEqual.size) :
    NumberCode p btcdRV64Op0NotEqualBase btcdRV64Op0NotEqual 1 58
      (fun got => boolNumber (got[0]! ≠ 0)) [76] where
  start := by number_start btcdRV64Op0NotEqual btcdRV64Op0NotEqualBase 58 32
  more := by
    intro k r m f self lt
    omega
  fail := by
    intro k r m f link lt image stack bad home even read
    obtain rfl : k = 0 := by omega
    number_fail btcdRV64Op0NotEqual btcdRV64Op0NotEqualBase 58 42
  push := by
    intro k r m f self got last count image stack fine own read align length small values top
    obtain rfl : k = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero length
    number_push btcdRV64Op0NotEqual btcdRV64Op0NotEqualBase 58 18 24
    have low := small last (by simp)
    by_cases zero : last = 0
    · rw [ite_eq_left (by rw [top]; simpa using (zero_small low).mpr zero)]
      rv_block mapped
      number_answer 76 (by
        change r 10 = _
        rw [top, zero]
        exact bool_false (not_not_intro rfl))
    · rw [ite_eq_right (by rw [top]; simpa using mt (zero_small low).mp zero)]
      rv_block mapped
      number_answer 76 (bool_true zero)
  done := by
    intro e r m f link mem image stack home even read
    obtain rfl := List.mem_singleton.mp mem
    number_done btcdRV64Op0NotEqual btcdRV64Op0NotEqualBase 76 24
  even := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    number_small

end BtcLean.Impl.ISA.RV64.Arithmetic
