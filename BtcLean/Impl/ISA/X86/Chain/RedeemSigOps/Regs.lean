import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The registers of Core's count for a redeem script on x86-64

`RedeemRegs` describes the registers in the walk over the script of the input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The registers of the loop. The function was called with `r`. -/
structure RedeemRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 120#64
  /-- The script of the input. -/
  u3 : u 3 = r 6
  /-- The vector. -/
  u5 : u 5 = r 4 - 104#64
  /-- The direction flag. -/
  df : Forward u
  /-- Registers that the function never touches. -/
  kept : Keeps [13, 14, 15] u r

end BtcLean.Impl.ISA.X86.Chain
