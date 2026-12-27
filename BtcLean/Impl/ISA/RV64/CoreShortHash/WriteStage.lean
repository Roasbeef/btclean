import BtcLean.Impl.ISA.RV64.CoreShortHash.WriteCall

/-!
  # Between the pieces of Write of Core's SHA-1 or RIPEMD-160 on RV64

  `Write` first fills a started block, then compresses one full block after the
  other and keeps the rest. Between these pieces the object took in a prefix of
  the input.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Taken)
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

/-- The state after `k` of `n` bytes. The call started with the registers `r` and the
memory `m`. Now the registers are `u` and the memory is `heap`. -/
structure WriteStage (h : ShortHash) (p : Permissions) (cell : Word) (m : Memory)
    (r : Nat → Word) (n k : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program h p cell heap
  /-- The frame has 80 bytes. -/
  u2 : u 2 = r 2 - 80#64
  /-- S1 points to the object. -/
  u9 : u 9 = r 10
  /-- S4 points to the stack guard. -/
  u20 : u 20 = cell
  /-- S5 is the end of the input. -/
  u21 : u 21 = r 11 + BitVec.ofNat 64 n
  /-- The function does not use these registers. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r
  /-- The frame has the return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The frame has S0. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The frame has S1. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The frame has S2. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The frame has S3. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The frame has S4. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The frame has S5. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The frame has S6. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The frame has a copy of the stack guard. -/
  copy : readLE heap (r 2 - 72#64) 8 = readLE m cell 8
  /-- Only the object and the stack changed. -/
  changes : Changes [(r 10, 96), (r 2 - 1104#64, 1104)] m heap
  /-- The object took in `k` bytes. -/
  taken : Taken h m heap (r 10) (slice m (r 11) k)

end BtcLean.Impl.ISA.RV64.CoreShortHash
