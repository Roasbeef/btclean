import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointRV64
import BtcLean.Impl.ISA.BlockImages.BtcdContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdLockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The code behind btcd's maybeAcceptBlockHeader

  The memory has the machine code of the function and of all functions of btcd
  that it calls.

  Checked claims:
  * `HeaderCode.frozen`: the code stays in memory during a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The machine code is in memory. -/
structure HeaderCode (G : Program) (m : Memory) : Prop where
  /-- The branches between the parts. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The package `workmath`. -/
  work : Linked G.p BtcdWorkRV64.image m
  /-- The hash of a header, its checks and its node. -/
  header : Linked G.p BtcdHeaderRV64.image m
  /-- The checks that need the headers before. -/
  context : Linked G.p BtcdContextRV64.image m
  /-- The checkpoints. -/
  points : Linked G.p BtcdCheckpointRV64.image m
  /-- The median time. -/
  time : Linked G.p BtcdTimeRV64.image m
  /-- The function itself. -/
  accept : Linked G.p BtcdAcceptRV64.image m
  /-- The block index. -/
  index : Linked G.p BtcdIndexRV64.image m
  /-- The view of the header chain. -/
  view : Linked G.p BtcdViewRV64.image m
  /-- The locks. -/
  lock : Linked G.p BtcdLockRV64.image m

/-- The code stays in memory during a run. -/
theorem HeaderCode.frozen {G : Program} {m heap : Memory} (h : HeaderCode G m)
    (keep : Frozen G.p m heap) : HeaderCode G heap :=
  ⟨h.jumps.frozen keep, h.work.frozen keep, h.header.frozen keep, h.context.frozen keep,
    h.points.frozen keep, h.time.frozen keep, h.accept.frozen keep, h.index.frozen keep,
    h.view.frozen keep, h.lock.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain
