import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockSort.Space
import BtcLean.Impl.ISA.RV64.Chain.TimeMove

/-!
  # The frame of the sort for block times on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.BlockSort

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame while the function sorts. The array has eleven places at `b` and
starts at the index `lo`. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (b : Word) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreHeaderRV64.image heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The start of the array. -/
  u9 : u 9 = b + BitVec.ofNat 64 (8 * lo)
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The end of the array. -/
  u21 : u 21 = b + 88#64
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
  sg : readLE heap (r 2 - 72#64) 8 = readLE heap cell 8
  /-- The function changed only the array and its stack. -/
  changes : Changes [(b, 88), (r 2 - 4176#64, 4176)] m heap

end BtcLean.Impl.ISA.RV64.Chain.BlockSort
