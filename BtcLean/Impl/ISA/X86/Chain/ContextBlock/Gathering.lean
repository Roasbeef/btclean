import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Stage

/-!
  # The type `Gathering`

  This type belongs to `Median.lean`:
  the median time in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Times stamp)
open Wide

/-- The function collects the times of the branch `es` from the index `lo` on. -/
structure Gathering (p : Permissions) (H : Heap (UserData p)) (fs n : Word) (r : Nat → Word)
    (m : Memory) (es : Branch) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p H fs n 0 r m u heap where
  /-- The first time. -/
  u13 : u 13 = r 4 - 536#64 + BitVec.ofNat 64 (8 * lo)
  /-- The end of the array. -/
  u14 : u 14 = r 4 - 448#64
  /-- The collected times. -/
  times : Times heap (r 4 - 536#64) (stamp es) lo 11

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
