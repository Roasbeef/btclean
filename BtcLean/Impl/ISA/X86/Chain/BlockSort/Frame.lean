import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.BlockSort.Space

/-!
  # The frame of the sort for block times on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.BlockSort

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame while the function sorts. The array has eleven places at `b` and
starts at the index `lo`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (b : Word)
    (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreHeaderAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 72#64
  /-- The start of the array. -/
  u5 : u 5 = b + BitVec.ofNat 64 (8 * lo)
  /-- The end of the array. -/
  u12 : u 12 = b + 88#64
  /-- The direction flag. -/
  df : Forward u
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8
  /-- The function changed only the array and its stack. -/
  changes : Changes [(b, 88), (r 4 - 4184#64, 4184)] m heap

end BtcLean.Impl.ISA.X86.Chain.BlockSort
