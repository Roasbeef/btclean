import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The code for btcd's soft fork state on x86-64

  The questions about a soft fork run code of five parts of the binary.

  Checked claims: none. This module names the images that must be in memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code is in the memory `m`. -/
structure VoteCode (G : Program) (m : Memory) : Prop where
  /-- The soft fork functions. -/
  votes : Linked G.p BtcdDeploymentAMD64.image m
  /-- The functions for block headers. -/
  header : Linked G.p BtcdHeaderAMD64.image m
  /-- The block index. -/
  index : Linked G.p BtcdIndexAMD64.image m
  /-- The work of a block. -/
  work : Linked G.p BtcdWorkAMD64.image m
  /-- The functions for times. -/
  time : Linked G.p BtcdTimeAMD64.image m

end BtcLean.Impl.ISA.X86.Chain
