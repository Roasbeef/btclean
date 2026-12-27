import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Code

/-!
  # The frame of `ContextualCheckBlockHeader` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers `u` and the memory `m` inside the function that was entered with
the registers `r`. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r u : Nat → Word) (m : Memory) :
    Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : HeaderCode p m
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 864#64
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r
  /-- The return address. -/
  s1 : readLE m (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE m (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE m (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE m (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE m (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE m (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE m (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE m (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE m (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE m (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE m (r 2 - 88#64) 8 = r 25
  /-- The copy of the guard. -/
  sg : readLE m (r 2 - 104#64) 8 = readLE m cell 8

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
