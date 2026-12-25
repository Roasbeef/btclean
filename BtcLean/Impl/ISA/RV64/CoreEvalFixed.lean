import BtcLean.Impl.ISA.RV64.CoreEvalCaller

/-!
  # What holds while RV64 EvalScript runs a script

  EvalScript does not run a script of more than 10000 bytes. So this bound
  holds in the loop and in every handler.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open CoreSpend

/-- The facts of the caller, for a script that is not too long. -/
structure EvalFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) : Prop extends
    EvalCaller p H lib S base start cell E where
  /-- A longer script is not run. -/
  small : E.code.length ≤ 10000

end BtcLean.Impl.ISA.RV64.CoreEval
