import BtcLean.Script.Interpreter

/-!
  # The numbers of the reference state that fit in a register

  The compiled interpreters keep some numbers of the reference state in 32
  bits. The limits of the script language keep these numbers small.

  Checked claims:
  * This module states the bounds. It has no theorem.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (ExecState)

/-- The bounds on the reference state when the next token starts at the
position `pos` of the script. -/
structure Counted (pos : Nat) (s : ExecState) : Prop where
  /-- The opcode count. -/
  count : s.opCount ≤ 201
  /-- Each open conditional had its own opcode. -/
  open_ : s.conditions.length ≤ s.opcodePosition
  /-- Each opcode had at least one byte. -/
  position : s.opcodePosition ≤ pos
  /-- The elements on both stacks. The first opcode of a script may see a
  stack with millions of elements from a witness. -/
  few : s.stack.length + s.altStack.length ≤ 4000000
  /-- The elements on the alternative stack, which starts empty. -/
  side : s.altStack.length ≤ 1000

end BtcLean.Impl.ISA.Spend
