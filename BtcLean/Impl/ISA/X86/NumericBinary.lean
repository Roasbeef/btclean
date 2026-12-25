import BtcLean.Impl.ISA.X86.NumericBlocks

/-!
  # The code of btcd's opcodes with two numbers on x86-64

  Checked claims:
  * The functions for OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, OP_NUMEQUAL and
    OP_NUMNOTEQUAL have the shape of a numeric opcode with the value of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- The code of OP_ADD. -/
theorem add_code (code : Linked p I start (btcdAMD64OpAddBase, btcdAMD64OpAdd))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpAddBase 2
      (fun got => (fun a b : Int => a + b) got[1]! got[0]!) [93] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    numeric_two user code h text run fine top self one stk b
    have sum : BitVec.ofInt 64 b + BitVec.ofInt 64 last = BitVec.ofInt 64 (last + b) := by
      rw [BitVec.ofInt_add, BitVec.add_comm]
    numeric_answer user h deep run 24 93 sum
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    have := small got[1]! (by simp [length])
    dsimp only
    omega

/-- The code of OP_SUB. -/
theorem sub_code (code : Linked p I start (btcdAMD64OpSubBase, btcdAMD64OpSub))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpSubBase 2
      (fun got => (fun a b : Int => a - b) got[1]! got[0]!) [95] where
  opens := by numeric_opens user code 40 32 24
  more := by
    intro sp g link stk depth cost first s got v lt h deep run fine top
    obtain rfl := List.eq_nil_of_length_eq_zero (show got.length = 0 by omega)
    numeric_keeps user code h deep run fine top 16 24 v stk
  fail := by numeric_fails user code 40 32
  push := by
    intro sp g link stk depth cost first s got last count h deep small run fine top
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show got.length = 1 by omega)
    numeric_two user code h text run fine top self one stk b
    have rest : BitVec.ofInt 64 last - BitVec.ofInt 64 b = BitVec.ofInt 64 (last - b) := by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    numeric_answer user h deep run 24 95 rest
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    have := small got[0]! (by simp [length])
    have := small got[1]! (by simp [length])
    dsimp only
    omega

/-- The code of OP_BOOLAND. -/
theorem boolAnd_code (code : Linked p I start (btcdAMD64OpBoolAndBase, btcdAMD64OpBoolAnd))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpBoolAndBase 2
      (fun got => (fun a b : Int => boolNumber (a ≠ 0 ∧ b ≠ 0)) got[1]! got[0]!) [92, 106] where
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
    have zero {v : Int} (few : v.natAbs < 2 ^ 31) :
        (BitVec.ofInt 64 v == 0) = decide (v = 0) :=
      decide_eq_decide.mpr (same_small (w := 0) (by omega) (by decide))
    numeric_two user code h text run fine top self one stk b
    rw [zero low]
    by_cases first : b = 0
    · rw [ite_eq_left (by simpa using first)]
      go_step text run [self]
      numeric_answer user h deep run 24 106 (bool_false fun both => both.2 first)
    rw [ite_eq_right (by simpa using first)]
    go_step text run [top]
    rw [zero high]
    by_cases second : last = 0
    · rw [ite_eq_left (by simpa using second)]
      go_step text run [self]
      numeric_answer user h deep run 24 106 (bool_false fun both => both.1 second)
    rw [ite_eq_right (by simpa using second)]
    go_step text run [self]
    numeric_answer user h deep run 24 92 (bool_true ⟨second, first⟩)
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_BOOLOR. -/
theorem boolOr_code (code : Linked p I start (btcdAMD64OpBoolOrBase, btcdAMD64OpBoolOr))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpBoolOrBase 2
      (fun got => (fun a b : Int => boolNumber (a ≠ 0 ∨ b ≠ 0)) got[1]! got[0]!) [92, 106] where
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
    have zero {v : Int} (few : v.natAbs < 2 ^ 31) :
        (BitVec.ofInt 64 v == 0) = decide (v = 0) :=
      decide_eq_decide.mpr (same_small (w := 0) (by omega) (by decide))
    numeric_two user code h text run fine top self one stk b
    rw [zero low]
    by_cases first : b = 0
    · rw [ite_eq_right (by simpa using first)]
      go_step text run [top]
      rw [zero high]
      by_cases second : last = 0
      · rw [ite_eq_left (by simpa using second)]
        go_step text run [self]
        numeric_answer user h deep run 24 106
          (bool_false fun either => either.elim (· second) (· first))
      rw [ite_eq_right (by simpa using second)]
      go_step text run [self]
      numeric_answer user h deep run 24 92 (bool_true (.inl second))
    rw [ite_eq_left (by simpa using first)]
    go_step text run [self]
    numeric_answer user h deep run 24 92 (bool_true (.inr first))
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_NUMEQUAL. -/
theorem numEqual_code (code : Linked p I start (btcdAMD64OpNumEqualBase, btcdAMD64OpNumEqual))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpNumEqualBase 2
      (fun got => (fun a b : Int => boolNumber (a = b)) got[1]! got[0]!) [87, 101] where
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
    have same : (BitVec.ofInt 64 last == BitVec.ofInt 64 b) = decide (last = b) :=
      decide_eq_decide.mpr (same_small (by omega) (by omega))
    numeric_two user code h text run fine top self one stk b
    rw [same]
    by_cases equal : last = b
    · rw [ite_eq_right (by simpa using equal)]
      go_step text run [self]
      numeric_answer user h deep run 24 87 (bool_true equal)
    rw [ite_eq_left (by simpa using equal)]
    go_step text run [self]
    numeric_answer user h deep run 24 101 (bool_false equal)
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

/-- The code of OP_NUMNOTEQUAL. -/
theorem numNotEqual_code
    (code : Linked p I start (btcdAMD64OpNumNotEqualBase, btcdAMD64OpNumNotEqual))
    (user : Canonical p) :
    Code p H I start btcdAMD64OpNumNotEqualBase 2
      (fun got => (fun a b : Int => boolNumber (a ≠ b)) got[1]! got[0]!) [87, 101] where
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
    have same : (BitVec.ofInt 64 last == BitVec.ofInt 64 b) = decide (last = b) :=
      decide_eq_decide.mpr (same_small (by omega) (by omega))
    numeric_two user code h text run fine top self one stk b
    rw [same]
    by_cases equal : last = b
    · rw [ite_eq_left (by simpa using equal)]
      go_step text run [self]
      numeric_answer user h deep run 24 101 (bool_false (not_not.mpr equal))
    rw [ite_eq_right (by simpa using equal)]
    go_step text run [self]
    numeric_answer user h deep run 24 87 (bool_true equal)
  done := by numeric_done user code 40 32
  canonical := by constructor <;> decide
  small := by
    intro got length small
    unfold boolNumber
    dsimp only
    split <;> decide

end BtcLean.Impl.ISA.X86.Numeric
