import BtcLean.Impl.ISA.RV64.CoreEvalCaller

/-!
  # What holds while RV64 EvalScript runs a script

  Before tapscript EvalScript does not run a script of more than 10000
  bytes. A longer tapscript is possible, but this proof stops at 4000000
  bytes. So a bound holds in the loop and in every handler.

  Checked claims:
  * `EvalFixed.fits`: no version of the call has a script of more than 4000000
    bytes.
  * `EvalFixed.short`: before tapscript the limit is 10000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open CoreSpend

/-- The facts of the caller, for a script that is not too long. -/
structure EvalFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) : Prop extends
    EvalCaller p H lib S base start cell E where
  /-- A longer script is not run. -/
  small : E.code.length ≤ E.limit

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell : Word} {E : EvalCall}

/-- The script fits in a block of storage. -/
theorem EvalFixed.fits (h : EvalFixed p H lib S base start cell E) : E.code.length ≤ 4000000 :=
  h.small.trans E.limit_le

/-- Before tapscript the script is shorter. -/
theorem EvalFixed.short (h : EvalFixed p H lib S base start cell E) (old : E.version ≠ 3#64) :
    E.code.length ≤ 10000 :=
  EvalCall.limit_old old ▸ h.small

end BtcLean.Impl.ISA.RV64.CoreEval
