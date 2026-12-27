import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Stage
import BtcLean.Impl.ISA.RV64.Chain.Stamp

/-!
  # The block times in the frame of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function collects the times of the branch `es` from the index `lo` on. -/
structure Gathering (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell n : Word)
    (r : Nat → Word) (m : Memory) (es : Branch) (lo : Nat) (u : Nat → Word)
    (heap : Memory) : Prop extends Stage p lib H cell n 0 r m u heap where
  /-- The start of the array. -/
  u13 : u 13 = r 2 - 592#64
  /-- The first time. -/
  u23 : u 23 = r 2 - 592#64 + BitVec.ofNat 64 (8 * lo)
  /-- The end of the array. -/
  u24 : u 24 = r 2 - 504#64
  /-- The collected times. -/
  times : Times heap (r 2 - 592#64) (stamp es) lo 11

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
