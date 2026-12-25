import BtcLean.Impl.ISA.X86.NumericBlocks

/-!
  # The code of btcd's order opcodes on x86-64

  Checked claims:
  * The functions for OP_LESSTHAN, OP_GREATERTHAN, OP_LESSTHANOREQUAL,
    OP_GREATERTHANOREQUAL, OP_MIN and OP_MAX have the shape of a numeric opcode
    with the value of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- The code of OP_LESSTHAN. -/
theorem lessThan_code (code : Linked p I start (btcdAMD64OpLessThanBase, btcdAMD64OpLessThan))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpLessThanBase 2
      (fun got => (fun a b : Int => boolNumber (a < b)) got[1]! got[0]!) [87, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : b ≤ last
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101 (bool_false (not_lt.mpr order))
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self]
    numeric_answer user h deep run 24 87 (bool_true (not_le.mp order))
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_GREATERTHAN. -/
theorem greaterThan_code
    (code : Linked p I start (btcdAMD64OpGreaterThanBase, btcdAMD64OpGreaterThan))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpGreaterThanBase 2
      (fun got => (fun a b : Int => boolNumber (a > b)) got[1]! got[0]!) [87, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : last ≤ b
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101 (bool_false (not_lt.mpr order))
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self]
    numeric_answer user h deep run 24 87 (bool_true (not_le.mp order))
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_LESSTHANOREQUAL. -/
theorem lessThanOrEqual_code
    (code : Linked p I start (btcdAMD64OpLessThanOrEqualBase, btcdAMD64OpLessThanOrEqual))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpLessThanOrEqualBase 2
      (fun got => (fun a b : Int => boolNumber (a ≤ b)) got[1]! got[0]!) [87, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : b < last
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101 (bool_false (not_le.mpr order))
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self]
    numeric_answer user h deep run 24 87 (bool_true (not_lt.mp order))
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_GREATERTHANOREQUAL. -/
theorem greaterThanOrEqual_code
    (code : Linked p I start (btcdAMD64OpGreaterThanOrEqualBase, btcdAMD64OpGreaterThanOrEqual))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpGreaterThanOrEqualBase 2
      (fun got => (fun a b : Int => boolNumber (a ≥ b)) got[1]! got[0]!) [87, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : last < b
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101 (bool_false (not_le.mpr order))
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self]
    numeric_answer user h deep run 24 87 (bool_true (not_lt.mp order))
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_MIN. -/
theorem min_code (code : Linked p I start (btcdAMD64OpMinBase, btcdAMD64OpMin))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpMinBase 2
      (fun got => (fun a b : Int => if a < b then a else b) got[1]! got[0]!) [85, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : b ≤ last
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101
        (congrArg (BitVec.ofInt 64) (ite_eq_right (not_lt.mpr order)).symm)
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self, top]
    numeric_answer user h deep run 24 85
      (congrArg (BitVec.ofInt 64) (ite_eq_left (not_le.mp order)).symm)
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    have := small got[1]! (by simp [length])
    dsimp only
    split <;> omega

/-- The code of OP_MAX. -/
theorem max_code (code : Linked p I start (btcdAMD64OpMaxBase, btcdAMD64OpMax))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpMaxBase 2
      (fun got => (fun a b : Int => if a > b then a else b) got[1]! got[0]!) [85, 101] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    have low := small b (by simp)
    have high := small last (by simp)
    numeric_two user code h text run fine top self one stk b
    rw [toInt_small (by omega), toInt_small (by omega)]
    by_cases order : last ≤ b
    · rw [ite_eq_left (by simpa using order)]
      go_step text run [self]
      numeric_answer user h deep run 24 101
        (congrArg (BitVec.ofInt 64) (ite_eq_right (not_lt.mpr order)).symm)
    rw [ite_eq_right (by simpa using order)]
    go_step text run [self, top]
    numeric_answer user h deep run 24 85
      (congrArg (BitVec.ofInt 64) (ite_eq_left (not_le.mp order)).symm)
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    have := small got[1]! (by simp [length])
    dsimp only
    split <;> omega

end BtcLean.Impl.ISA.X86.Numeric
