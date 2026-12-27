import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FindSite

/-!
# The frame of the lookup in a coin cache on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame of `_M_find_before_node`. -/
structure FindFrame (p : Permissions) (fs : Word) (r u : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- A register that the function does not use. -/
  u15 : u 15 = r 15
  /-- The direction flag. -/
  df : Forward u
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 8#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 16#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 24#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 32#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 40#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8
  /-- Only the stack has changed. -/
  changes : Changes [(r 4 - 88#64, 88)] m heap

end BtcLean.Impl.ISA.X86.Chain
