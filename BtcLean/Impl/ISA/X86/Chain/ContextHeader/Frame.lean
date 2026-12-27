import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Code

/-!
  # The frame of `ContextualCheckBlockHeader` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers `u` and the memory `heap` inside the function that was entered
with the registers `r` and the memory `m`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : HeaderCode p heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 808#64
  /-- The frame pointer. -/
  u5 : u 5 = r 4 - 8#64
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The return address. -/
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The caller's R15. -/
  s15 : readLE heap (r 4 - 16#64) 8 = r 15
  /-- The caller's R14. -/
  s14 : readLE heap (r 4 - 24#64) 8 = r 14
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 32#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 40#64) 8 = r 12
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
