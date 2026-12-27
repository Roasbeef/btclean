import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Busy
import BtcLean.Impl.ISA.RV64.Chain.Stamp

/-!
  # The block times in the frame of `ContextualCheckBlockHeader` on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame while the function collects the times of the branch `es` from the
index `lo` on. The header has the time `t`. -/
structure Gathering (p : Permissions) (lib : Library) (cell a : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : Word) (es : Branch) (lo : Nat) (u : Nat → Word)
    (heap : Memory) : Prop extends Busy p lib cell a n r u heap where
  /-- The first time. -/
  u8 : u 8 = r 2 - 568#64 + BitVec.ofNat 64 (8 * lo)
  /-- The start of the array. -/
  u20 : u 20 = r 2 - 568#64
  /-- The end of the array. -/
  u22 : u 22 = r 2 - 480#64
  /-- The time of the header. -/
  u25 : u 25 = t
  /-- The collected times. -/
  times : Times heap (r 2 - 568#64) (stamp es) lo 11
  /-- Only the stack has changed. -/
  changes : Changes [(r 2 - 17248#64, 17248)] m heap
  /-- The code outside the proof has changed only writable bytes. -/
  later : Later p m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
