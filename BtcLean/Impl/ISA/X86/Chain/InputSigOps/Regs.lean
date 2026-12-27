import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The registers of Core's witness count for an input on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers while the function has a witness to look at. The function was
called with `r`. It has saved all registers of its caller. -/
structure InputRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 184#64
  /-- The witness. -/
  u3 : u 3 = r 2
  /-- The vector for the program. -/
  u5 : u 5 = r 4 - 168#64
  /-- The place of the version. -/
  u14 : u 14 = r 4 - 184#64
  /-- The direction flag. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
