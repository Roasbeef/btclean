import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdContextAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.WitnessCode

/-!
  # The code for btcd's checkBlockContext on x86-64

  The function calls the check of the header, the check of the coinbase height and the check
  of the witness commitment. They come from nine images of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `checkBlockContext` are loaded. -/
structure BlockContextCode (G : Program) (m : Memory) : Prop where
  /-- The functions for the work of a block. -/
  work : Linked G.p BtcdWorkAMD64.image m
  /-- The functions for a header. -/
  header : Linked G.p BtcdHeaderAMD64.image m
  /-- The functions for a header behind other blocks. -/
  context : Linked G.p BtcdContextAMD64.image m
  /-- The functions for the checkpoints. -/
  points : Linked G.p BtcdCheckpointAMD64.image m
  /-- The functions for the time. -/
  time : Linked G.p BtcdTimeAMD64.image m
  /-- The functions for a block behind other blocks. -/
  block : Linked G.p BtcdBlockContextAMD64.image m
  /-- The functions for the witness commitment. -/
  witness : Linked G.p BtcdWitnessAMD64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesAMD64.image m

end BtcLean.Impl.ISA.X86.Chain
