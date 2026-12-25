import BtcLean.Impl.ISA.RV64.CoreEvalDupCode

/-!
  # Between the two copies of DUP on RV64

  Checked claims:
  * This module defines the registers after the first copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- The state in front of the comparison with the end of the outer block. -/
structure DupSite (E : EvalCall) (stop full : Word) (n : Nat) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = dupTest n
  /-- The local variables. -/
  hold : EvalHold E v.regs
  /-- The size of the element. -/
  size : v.regs 20 = word n
  /-- An empty copy also leaves zero in this register. -/
  zero : n = 0 → v.regs 14 = 0
  /-- The end of the stack. -/
  stop : v.regs 26 = stop
  /-- The end of the outer block. -/
  full : v.regs 13 = full

end BtcLean.Impl.ISA.RV64.CoreEval
