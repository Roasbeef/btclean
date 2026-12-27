import BtcLean.Impl.ISA.X86.Chain.HoldRegs
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The registers behind btcd's verifyReorganizationValidity on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide Go

/-- The function has popped its frame at `sp`, and the fixed registers have the values of the
caller. -/
structure VerifyExit (G : Program) (sp : Word) (J : VerifyPlace) (q : Nat → Word) : Prop where
  /-- The stack pointer. The return address is popped. -/
  top : q 4 = sp + 416#64
  /-- The caller's value of RBP. -/
  base : q 5 = J.base
  /-- The goroutine. -/
  thread : q 14 = G.thread
  /-- The low half of the zero register. -/
  low : q 46 = 0#64
  /-- The high half of the zero register. -/
  high : q 47 = 0#64
  /-- The direction flag is clear. -/
  forward : Forward q

end BtcLean.Impl.ISA.X86.Chain
