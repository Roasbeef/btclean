import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The frame of `SetCompact` in Core on RV64

  The function saves the registers of its caller and a copy of the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.SetCompact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame of the function after the prologue. -/
structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- Register 20. -/
  u20 : u 20 = r 10
  /-- Register 22. -/
  u22 : u 22 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r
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
  /-- The saved register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The saved register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The saved register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The copy of the stack guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = readLE m cell 8

end BtcLean.Impl.ISA.RV64.Chain.SetCompact
