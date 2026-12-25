import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOnStack

/-!
  # The rules of the numeric opcodes on the main stack

  Checked claims:
  * The rule of every arithmetic and comparison opcode only changes the main
    stack, and it is the rule with one, two or three operands.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.ISA.Loop
open BtcLean.Script BtcLean.Script.Interpreter

variable {ctx : Context}

/-- OP_1ADD only uses the main stack. -/
theorem oneAdd_stack : OnStack ctx 0x8b fun _ => unaryStack (· + 1) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_1SUB only uses the main stack. -/
theorem oneSub_stack : OnStack ctx 0x8c fun _ => unaryStack (· - 1) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_NEGATE only uses the main stack. -/
theorem negate_stack : OnStack ctx 0x8f fun _ => unaryStack (- ·) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_ABS only uses the main stack. -/
theorem abs_stack : OnStack ctx 0x90 fun _ => unaryStack (fun n => |n|) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_NOT only uses the main stack. -/
theorem not_stack : OnStack ctx 0x91 fun _ => unaryStack (fun n => boolNumber (n = 0)) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_0NOTEQUAL only uses the main stack. -/
theorem notEqual_stack : OnStack ctx 0x92 fun _ => unaryStack (fun n => boolNumber (n ≠ 0)) :=
  ⟨rfl, fun _ _ _ => unary_stack⟩

/-- OP_ADD only uses the main stack. -/
theorem add_stack : OnStack ctx 0x93 fun _ => binaryStack (· + ·) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_SUB only uses the main stack. -/
theorem sub_stack : OnStack ctx 0x94 fun _ => binaryStack (· - ·) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_BOOLAND only uses the main stack. -/
theorem boolAnd_stack :
    OnStack ctx 0x9a fun _ => binaryStack (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_BOOLOR only uses the main stack. -/
theorem boolOr_stack :
    OnStack ctx 0x9b fun _ => binaryStack (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_NUMEQUAL only uses the main stack. -/
theorem numEqual_stack : OnStack ctx 0x9c fun _ => binaryStack (fun a b => boolNumber (a = b)) := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change (binary _ st >>= fun s => .ok s) = _
  rw [← binary_stack]
  cases binary _ st <;> rfl

/-- OP_NUMNOTEQUAL only uses the main stack. -/
theorem numNotEqual_stack : OnStack ctx 0x9e fun _ => binaryStack (fun a b => boolNumber (a ≠ b)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_LESSTHAN only uses the main stack. -/
theorem lessThan_stack : OnStack ctx 0x9f fun _ => binaryStack (fun a b => boolNumber (a < b)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_GREATERTHAN only uses the main stack. -/
theorem greaterThan_stack : OnStack ctx 0xa0 fun _ => binaryStack (fun a b => boolNumber (a > b)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_LESSTHANOREQUAL only uses the main stack. -/
theorem lessThanOrEqual_stack :
    OnStack ctx 0xa1 fun _ => binaryStack (fun a b => boolNumber (a ≤ b)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_GREATERTHANOREQUAL only uses the main stack. -/
theorem greaterThanOrEqual_stack :
    OnStack ctx 0xa2 fun _ => binaryStack (fun a b => boolNumber (a ≥ b)) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_MIN only uses the main stack. -/
theorem min_stack : OnStack ctx 0xa3 fun _ => binaryStack (fun a b => if a < b then a else b) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_MAX only uses the main stack. -/
theorem max_stack : OnStack ctx 0xa4 fun _ => binaryStack (fun a b => if a > b then a else b) :=
  ⟨rfl, fun _ _ _ => binary_stack⟩

/-- OP_WITHIN only uses the main stack. -/
theorem within_onStack : OnStack ctx 0xa5 fun _ => withinStack :=
  ⟨rfl, fun _ _ _ => within_stack⟩

end BtcLean.Impl.ISA.Handler
