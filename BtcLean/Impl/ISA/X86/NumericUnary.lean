import BtcLean.Impl.ISA.X86.NumericBlocks

/-!
  # The code of btcd's opcodes with one number on x86-64

  Checked claims:
  * The functions for OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT and
    OP_0NOTEQUAL have the shape of a numeric opcode with the value of the Script
    rule.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- The code of OP_1ADD. -/
theorem oneAdd_code (code : Linked p I start (btcdAMD64Op1AddBase, btcdAMD64Op1Add))
    (user : Canonical p) :
    Code p H I start btcdAMD64Op1AddBase 1 (fun got => got[0]! + 1) [69] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_last code h text run fine top self 16 stk
    numeric_answer user h deep run 16 69 (BitVec.ofInt_add last 1).symm
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    omega

/-- The code of OP_1SUB. -/
theorem oneSub_code (code : Linked p I start (btcdAMD64Op1SubBase, btcdAMD64Op1Sub))
    (user : Canonical p) :
    Code p H I start btcdAMD64Op1SubBase 1 (fun got => got[0]! - 1) [69] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_last code h text run fine top self 16 stk
    have less : BitVec.ofInt 64 last + -1 = BitVec.ofInt 64 (last - 1) := by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add]
      rfl
    numeric_answer user h deep run 16 69 less
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    omega

/-- The code of OP_NEGATE. -/
theorem negate_code (code : Linked p I start (btcdAMD64OpNegateBase, btcdAMD64OpNegate))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpNegateBase 1 (fun got => -got[0]!) [70] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_last code h text run fine top self 16 stk
    numeric_answer user h deep run 16 70 (BitVec.ofInt_neg).symm
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    omega

/-- The code of OP_ABS. -/
theorem abs_code (code : Linked p I start (btcdAMD64OpAbsBase, btcdAMD64OpAbs))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpAbsBase 1 (fun got => |got[0]!|) [77] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    have low := small last (by simp)
    numeric_text code h text run
    go_step text run [fine]
    simp only [beq_self_eq_true, ↓reduceIte]
    have self := known% h 16 8 stk
    go_step text 67 run [top]
    rw [toInt_small (by omega)]
    by_cases sign : last < 0
    · rw [ite_eq_left (by simpa using sign)]
      dsimp only
      go_step text run [self]
      numeric_answer user h deep run 16 77
        (BitVec.ofInt_neg.symm.trans (congrArg _ (abs_of_neg sign).symm))
    rw [ite_eq_right (by simpa using sign)]
    dsimp only
    go_step text run [self]
    numeric_answer user h deep run 16 77
      (congrArg (BitVec.ofInt 64) (abs_of_nonneg (not_lt.mp sign)).symm)
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    rw [Int.natAbs_abs]
    omega

/-- The code of OP_NOT. -/
theorem not_code (code : Linked p I start (btcdAMD64OpNotBase, btcdAMD64OpNot))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpNotBase 1 (fun got => boolNumber (got[0]! = 0)) [62, 78] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_last code h text run fine top self 16 stk
    have low := small last (by simp)
    have zero : (BitVec.ofInt 64 last == 0) = decide (last = 0) :=
      decide_eq_decide.mpr (same_small (w := 0) (by omega) (by decide))
    rw [zero]
    by_cases none : last = 0
    · rw [ite_eq_right (by simpa using none)]
      go_step text run [self]
      numeric_answer user h deep run 16 62 (bool_true none)
    rw [ite_eq_left (by simpa using none)]
    go_step text run [self]
    numeric_answer user h deep run 16 78 (bool_false none)
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    unfold boolNumber
    split <;> decide

/-- The code of OP_0NOTEQUAL. -/
theorem notEqual_code (code : Linked p I start (btcdAMD64Op0NotEqualBase, btcdAMD64Op0NotEqual))
    (user : Canonical p) :
    Code p H I start btcdAMD64Op0NotEqualBase 1 (fun got => boolNumber (got[0]! ≠ 0)) [79] where
  opens := by numeric_opens user code 32 24 16
  more := by
    intro sp g link stk depth cost first s got v lt
    omega
  fail := by numeric_fails user code 32 24
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    have low := small last (by simp)
    have zero : (BitVec.ofInt 64 last == 0) = decide (last = 0) :=
      decide_eq_decide.mpr (same_small (w := 0) (by omega) (by decide))
    numeric_text code h text run
    go_step text run [fine]
    simp only [beq_self_eq_true, ↓reduceIte]
    have self := known% h 16 8 stk
    go_step text 66 run [top]
    rw [zero]
    by_cases none : last = 0
    · rw [ite_eq_right (by simpa using none)]
      dsimp only
      go_step text run [self]
      numeric_answer user h deep run 16 79
        (top.trans ((congrArg (BitVec.ofInt 64) none).trans (bool_false (not_not.mpr none))))
    rw [ite_eq_left (by simpa using none)]
    dsimp only
    go_step text run [self]
    numeric_answer user h deep run 16 79 (bool_true none)
  done := by numeric_done user code 32 24
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    unfold boolNumber
    split <;> decide

end BtcLean.Impl.ISA.X86.Numeric
