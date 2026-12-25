import BtcLean.Impl.ISA.RV64.CoreEvalSite
import BtcLean.Impl.ISA.RV64.CoreHelperFrame

/-!
  # The arguments of EvalChecksig on RV64

  Checked claims:
  * This module defines the state at the call. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open CoreSpend

/-- The registers and the two words on the stack at the call. -/
structure CheckArgs (E : EvalCall) (place : Word) (u : State) : Prop where
  /-- The entry of EvalChecksig. -/
  pc : u.pc = helperEntry
  /-- The stack pointer. -/
  top : u.regs 2 = E.sp
  /-- The return address. -/
  link : u.regs 1 = evalEntry + 7352
  /-- The signature. -/
  sig : u.regs 10 = place
  /-- The key. -/
  key : u.regs 11 = place + 24#64
  /-- The start of the script code. -/
  first : u.regs 12 = E.codeStart
  /-- Its end. -/
  last : u.regs 13 = E.stop
  /-- The flags. -/
  flags : u.regs 15 = E.flags
  /-- The checker. -/
  checker : u.regs 16 = E.checker
  /-- The signature version. -/
  version : u.regs 17 = E.version
  /-- The address of the status. -/
  err : readLE u.mem E.sp 8 = E.err
  /-- The address of the result byte. -/
  out : readLE u.mem (E.sp + 8#64) 8 = E.sp + 202#64

end BtcLean.Impl.ISA.RV64.CoreEval
