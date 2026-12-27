import BtcLean.Impl.ISA.BlockImages.BtcdAcceptAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdContextAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdLockAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Program
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # The code behind btcd's maybeAcceptBlockHeader on x86-64

  The memory has the machine code of the function and of all functions of btcd
  that it calls.

  Checked claims:
  * `AcceptCode.frozen`: the code stays in memory during a run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide Go

/-- The machine code is in memory. -/
structure AcceptCode (G : Program) (m : Memory) : Prop where
  /-- The package `workmath`. -/
  work : Linked G.p BtcdWorkAMD64.image m
  /-- The hash of a header, its checks and its node. -/
  header : Linked G.p BtcdHeaderAMD64.image m
  /-- The checks that need the headers before. -/
  context : Linked G.p BtcdContextAMD64.image m
  /-- The checkpoints. -/
  points : Linked G.p BtcdCheckpointAMD64.image m
  /-- The median time. -/
  time : Linked G.p BtcdTimeAMD64.image m
  /-- The function itself. -/
  accept : Linked G.p BtcdAcceptAMD64.image m
  /-- The block index. -/
  index : Linked G.p BtcdIndexAMD64.image m
  /-- The view of the header chain. -/
  view : Linked G.p BtcdViewAMD64.image m
  /-- The locks. -/
  lock : Linked G.p BtcdLockAMD64.image m

/-- The code stays in memory during a run. -/
theorem AcceptCode.frozen {G : Program} {m heap : Memory} (h : AcceptCode G m)
    (keep : Frozen (user G.p) m heap) : AcceptCode G heap :=
  ⟨h.work.frozen keep, h.header.frozen keep, h.context.frozen keep, h.points.frozen keep,
    h.time.frozen keep, h.accept.frozen keep, h.index.frozen keep, h.view.frozen keep,
    h.lock.frozen keep⟩

end BtcLean.Impl.ISA.X86.Chain
