import BtcLean.Impl.ISA.X86.InterpreterCaller

/-!
  # What a call of EvalScript needs on x86-64 to run its script

  EvalScript does not run a script over the limit of its signature version.
  So the bound on the length holds from the first opcode on.

  Checked claims:
  * `EvalFixed.fits`: no version of the call has a script of more than 4000000
    bytes.
  * `EvalFixed.short`: before tapscript the limit is 10000 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The facts of the caller, for a script that is not too long. -/
structure EvalFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) : Prop extends
    EvalCaller p H lib S base start fs E where
  /-- A longer script is not run. -/
  small : E.code.length ≤ E.limit

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {E : EvalCall}

/-- The script fits in a block of storage. -/
theorem EvalFixed.fits (h : EvalFixed p H lib S base start fs E) : E.code.length ≤ 4000000 :=
  h.small.trans E.limit_le

/-- Before tapscript the script is shorter. -/
theorem EvalFixed.short (h : EvalFixed p H lib S base start fs E) (old : E.version ≠ 3#64) :
    E.code.length ≤ 10000 :=
  EvalCall.limit_old old ▸ h.small

end BtcLean.Impl.ISA.X86.Interpreter
