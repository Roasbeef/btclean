import BtcLean.Impl.ISA.LoopOnStack

/-!
  # The rules of the opcodes that push a number

  OP_1NEGATE and OP_1 to OP_16 push a fixed number, and OP_DEPTH pushes the
  number of the items. The rules do not depend on the architecture.

  Checked claims:
  * The rule of these 18 opcodes puts the minimal encoding of one number on the
    main stack and never fails.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (Context Opcode)
open BtcLean.Script.ScriptNum (encode)

variable {op : UInt8} {n : Int}

/-- The opcode pushes this number when the main stack is `stack`. -/
def Pushes (ctx : Context) (op : UInt8) (stack : List (List UInt8)) (n : Int) : Prop :=
  ∃ rule : StackRule, OnStack ctx op rule ∧ ∀ data, rule data stack = .ok (encode n :: stack)

/-- An opcode with a fixed number pushes it on every stack. -/
theorem pushes_number (ctx : Context) (stack : List (List UInt8))
    (h : Opcode.ofByte op = .pushNumber n) : Pushes ctx op stack n := by
  refine ⟨fun _ stack => .ok (encode n :: stack), ?_, fun _ => rfl⟩
  rw [OnStack, h]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- OP_DEPTH pushes the number of the items. -/
theorem pushes_depth (ctx : Context) (stack : List (List UInt8)) :
    Pushes ctx 116 stack stack.length := by
  refine ⟨fun _ stack => .ok (encode stack.length :: stack), ?_, fun _ => rfl⟩
  rw [OnStack, show Opcode.ofByte 116 = .depth by decide]
  exact ⟨rfl, fun _ _ _ => rfl⟩

end BtcLean.Impl.ISA.Loop
