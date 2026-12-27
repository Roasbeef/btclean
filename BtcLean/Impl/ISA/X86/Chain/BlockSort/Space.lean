import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The memory of the sort for block times on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.BlockSort

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the function that was entered with the registers `r` and the
array of eleven places at `b`. -/
structure Space (p : Permissions) (r : Nat → Word) (b : Word) : Prop where
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)
  /-- The return address. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The array. -/
  array : Owned (reads p) (writes p) 8 (b, 88)
  /-- The array is not on the stack of the function. -/
  gap : Apart (r 4 - 4184#64, 4192) (b, 88)

end BtcLean.Impl.ISA.X86.Chain.BlockSort
