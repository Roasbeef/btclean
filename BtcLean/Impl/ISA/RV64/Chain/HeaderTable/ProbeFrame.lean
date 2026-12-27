import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.HashCode

/-!
  # The stack frame of the search in a bucket of the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame of the function. -/
structure ProbeFrame (cell : Word) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The guard. -/
  u22 : u 22 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 72#64) 8 = readLE m cell 8
  /-- Only the stack has changed. -/
  changes : Changes [(r 2 - 4176#64, 4176)] m heap

end BtcLean.Impl.ISA.RV64.Chain
