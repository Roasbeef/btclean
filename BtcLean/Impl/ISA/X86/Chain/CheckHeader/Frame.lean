import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Code

/-!
  # The frame of `CheckBlockHeader` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The registers `u` and the memory `heap` inside the function that was entered
with the registers `r` and the memory `m`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The code of the function. -/
  header : Linked p CoreHeaderAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 152#64
  /-- Registers that the function never touches. -/
  kept : Keeps [14, 15] u r
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The return address. -/
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

end BtcLean.Impl.ISA.X86.Chain.CheckHeader
