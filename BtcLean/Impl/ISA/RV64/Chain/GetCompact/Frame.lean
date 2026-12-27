import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The frame of `GetCompact` in Core on RV64

  The function saves the registers of its caller and a copy of the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.GetCompact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the function saved and the registers that it keeps. -/
structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (neg : Bool)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- Register 9. -/
  u9 : u 9 = flag neg
  /-- Register 20. -/
  u20 : u 20 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r
  /-- The saved register 1. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The saved register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The saved register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The saved register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The saved register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The saved register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The copy of the stack guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE m cell 8
  /-- Only these bytes changed. -/
  changes : Changes [(r 2 - 4352#64, 4352)] m heap

end BtcLean.Impl.ISA.RV64.Chain.GetCompact
