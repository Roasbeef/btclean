import BtcLean.Impl.ISA.X86.CoreSha256.WriteCall

/-!
  # Between the pieces of Core's CSHA256::Write on x86-64

  `Write` first fills a started block, then compresses full blocks and keeps
  the rest. Between these pieces the object took in a prefix of the input.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core.Sha (Taken slice)
open Wide

/-- The state after `k` bytes. The call started with the registers `r`
and the memory `m`. Now the registers are `u` and the memory is `heap`. -/
structure WriteStage (p : Permissions) (fs : Word) (m : Memory) (r : Nat → Word) (k : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p fs heap
  /-- The frame has 56 bytes. -/
  u4 : u 4 = r 4 - 56#64
  /-- RBP points to the object. -/
  u5 : u 5 = r 7
  /-- The function does not use R15. -/
  u15 : u 15 = r 15
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The frame has R14. -/
  s14 : readLE heap (r 4 - 8#64) 8 = r 14
  /-- The frame has R13. -/
  s13 : readLE heap (r 4 - 16#64) 8 = r 13
  /-- The frame has R12. -/
  s12 : readLE heap (r 4 - 24#64) 8 = r 12
  /-- The frame has RBP. -/
  s5 : readLE heap (r 4 - 32#64) 8 = r 5
  /-- The frame has RBX. -/
  s3 : readLE heap (r 4 - 40#64) 8 = r 3
  /-- The frame has a copy of the stack guard. -/
  copy : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  /-- Only the object and the stack changed. -/
  changes : Changes [(r 7, 104), (r 4 - 1096#64, 1096)] m heap
  /-- The object took in `k` bytes. -/
  taken : Taken m heap (r 7) (slice m (r 6) k)

end BtcLean.Impl.ISA.X86.CoreSha256
