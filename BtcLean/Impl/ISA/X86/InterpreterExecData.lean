import BtcLean.Impl.ISA.X86.InterpreterCallData

/-!
  # The execution data of EvalScript on x86-64

  The caller passes an object for facts that later calls need.
  OP_CODESEPARATOR stores its position there. The object lies on the shared
  stack, in the frame of the caller.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The part of the execution data that EvalScript may change. -/
structure EvalExec (S : Word × Nat) (E : EvalCall) : Prop where
  /-- It lies on the shared stack. -/
  inside : Part (E.exec, 40) S
  /-- It is not in the frame. -/
  apart : Apart E.range (E.exec, 40)
  /-- It is not in the header of the script stack. -/
  vec : Apart (E.exec, 40) (E.vec, 24)
  /-- The caller lets the function change it. -/
  listed : (E.exec, 40) ∈ E.blocks

end BtcLean.Impl.ISA.X86.Interpreter
