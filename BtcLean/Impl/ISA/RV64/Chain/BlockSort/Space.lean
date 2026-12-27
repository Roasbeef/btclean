import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The memory of the sort for block times on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.BlockSort

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The array of eleven places at `b` lies outside the stack of the function that
was entered with the registers `r`. -/
structure Space (p : Permissions) (r : Nat → Word) (b : Word) : Prop where
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176)
  /-- The array. -/
  array : Owned p.readable p.writable 8 (b, 88)
  /-- They do not overlap. -/
  gap : Apart (r 2 - 4176#64, 4176) (b, 88)

end BtcLean.Impl.ISA.RV64.Chain.BlockSort
