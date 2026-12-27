import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The frame of the division in Core on RV64

  The function saves the registers of its caller and a copy of the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.UintDiv

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the frame of the function holds. -/
structure Frame (cell : Word) (r : Nat → Word) (m heap : Memory) : Prop where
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
  /-- The saved register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The saved register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The saved register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The copy of the stack guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE m cell 8
  /-- Only these bytes changed. -/
  changes : Changes [(r 10, 32), (r 2 - 4400#64, 4400)] m heap

end BtcLean.Impl.ISA.RV64.Chain.UintDiv
