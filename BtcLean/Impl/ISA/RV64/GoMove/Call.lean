import BtcLean.Impl.ISA.RV64.WideGo

/-!
  # A call of memmove on RV64

  The two ranges may overlap.

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoMove

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- A call of memmove. It copies `n` bytes from A1 to A0. -/
structure Call (p : Permissions) (r : Nat → Word) (n : Nat) (up : Bool) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The source can be read. -/
  src : Shown p.readable 1 (r 11, n)
  /-- The destination can be written. -/
  dst : Owned p.readable p.writable 1 (r 10, n)
  /-- The size is a positive number for signed comparisons. -/
  small : n < 2 ^ 63
  /-- The copy starts at the low end if the source is not the lower range. -/
  order : if up then (r 10).toNat < (r 11).toNat else (r 11).toNat < (r 10).toNat

end BtcLean.Impl.ISA.RV64.GoMove
