import BtcLean.Impl.ISA.Spend.Run

/-!
  # Script steps on an unchanged main stack

  The state carries separate counters for opcode positions and
  counted operations. An earlier push can advance only the first.

  Checked claims:
  * An active OP_NOP with room increments both counters and leaves
    the initial stack untouched.
  * At count 201 every opcode above OP_16 fails before dispatch.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- A base interpreter state at the specified opcode position and
operation count with the given stack and no open conditionals. -/
def nopState (stack : List (List UInt8)) (pos count : Nat) : ExecState :=
  { ExecState.initial stack 0 with opcodePosition := pos, opCount := count }

/-- A base OP_NOP with room advances the two counters by one each. -/
theorem stepNop (ctx : Context) (base : ctx.sigVersion = .base)
    {stack : List (List UInt8)} (depth : stack.length ≤ 1000) (pos count nextByte : Nat)
    (room : count < 201) :
    step ctx ⟨97, []⟩ nextByte (nopState stack pos count) =
      .ok (nopState stack (pos + 1) (count + 1)) := by
  have kind : Opcode.ofByte 97 = .nop := by decide
  simp [step, dispatch, countOpcode, base, SigVersion.isPreTapscript, kind,
    Opcode.isDisabled, execute, nopState, ExecState.initial, bind, Except.bind,
    checkStackSize, show ¬ 201 < count + 1 by omega, show ¬ 1000 < stack.length by omega]

/-- In base mode with 201 counted operations, the next opcode above
OP_16 with no operand fails the operation count check. -/
theorem stepOverLimit (ctx : Context) (base : ctx.sigVersion = .base)
    (stack : List (List UInt8)) (pos nextByte : Nat) {op : UInt8} (high : 96 < op.toNat) :
    step ctx ⟨op, []⟩ nextByte (nopState stack pos 201) = .error .opCount := by
  simp [step, dispatch, countOpcode, base, SigVersion.isPreTapscript, nopState,
    ExecState.initial, bind, Except.bind, high]

end BtcLean.Impl.ISA.Spend
