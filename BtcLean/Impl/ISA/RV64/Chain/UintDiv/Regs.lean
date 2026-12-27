import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The registers of the division loop in Core on RV64

  Each round keeps these registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.UintDiv

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers of the main loop for the bit `s`. -/
structure Regs (cell : Word) (r : Nat → Word) (s : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- Register 8. -/
  u8 : u 8 = r 10
  /-- Register 9. -/
  u9 : u 9 = r 2 - 104#64
  /-- Register 18. -/
  u18 : u 18 = 18446744073709551615#64
  /-- Register 19. -/
  u19 : u 19 = r 2 - 172#64
  /-- Register 20. -/
  u20 : u 20 = cell
  /-- Register 21. -/
  u21 : u 21 = 1#64
  /-- Register 22. -/
  u22 : u 22 = r 2 - 200#64
  /-- Register 23. -/
  u23 : u 23 = s
  /-- Register 24. -/
  u24 : u 24 = r 2 - 168#64
  /-- Register 25. -/
  u25 : u 25 = r 2 - 136#64
  /-- Register 26. -/
  u26 : u 26 = r 2 - 136#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 27] u r

end BtcLean.Impl.ISA.RV64.Chain.UintDiv
