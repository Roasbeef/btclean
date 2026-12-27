import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Busy

/-!
  # The block times in the frame of `ContextualCheckBlockHeader` on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Branch Times stamp)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame while the function collects the times of the branch `es` from the
index `lo` on. The header has the time `t`. -/
structure Gathering (p : Permissions) (fs a : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (t : Word) (es : Branch) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop
    extends Busy p fs a n r m u heap where
  /-- The time of the header. -/
  u1 : u 1 = t
  /-- The end of the array. -/
  u14 : u 14 = r 4 - 448#64
  /-- The first time. -/
  first : readLE heap (r 4 - 784#64) 8 = r 4 - 536#64 + BitVec.ofNat 64 (8 * lo)
  /-- The collected times. -/
  times : Times heap (r 4 - 536#64) (stamp es) lo 11
  /-- Only the stack has changed. -/
  changes : Changes [(r 4 - 17208#64, 17208)] m heap
  /-- The code outside the proof has changed only writable bytes. -/
  later : Frozen (user p) m heap

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
