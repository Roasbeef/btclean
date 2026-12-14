import BtcLean.Script.Interpreter.Step

/-!
  # Base Script step for an active OP_CODESEPARATOR

  Checked claims:
  * With room for one operation and both stacks within the limit,
    the separator updates the suffix and advances both counters.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- An active base separator records the next byte, charges an
operation and advances the opcode position exactly once. -/
theorem step_separator (ctx : Context) (s : ExecState) (nextByte : Nat)
    (base : ctx.sigVersion = .base) (active : s.conditions.all id = true)
    (room : s.opCount < 201) (size : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx ⟨171, []⟩ nextByte s = .ok { s with
      codeSeparator := some (CodeSeparator.executed nextByte (UInt32.ofNat s.opcodePosition) false)
      opcodePosition := s.opcodePosition + 1
      opCount := s.opCount + 1 } := by
  have op : Opcode.ofByte 171 = .codeSeparator := by decide
  simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, base, op, Opcode.isDisabled,
    execute, bind, Except.bind, checkStackSize, active, show ¬ 201 < s.opCount + 1 by omega,
    show ¬ 1000 < s.stack.length + s.altStack.length by omega]

end BtcLean.Impl.ISA.Spend
