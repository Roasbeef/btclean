import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The code for btcd's checkBlockSanity on x86-64

  The check of a block runs functions from seven images of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `checkBlockSanity` are loaded. -/
structure SanityCode (G : Program) (m : Memory) : Prop where
  /-- The checks of transactions and blocks. -/
  sanity : Linked G.p BtcdSanityAMD64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesAMD64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions that count signature operations. -/
  sigOps : Linked G.p BtcdSigOpsAMD64.image m
  /-- The checks of headers. -/
  header : Linked G.p BtcdHeaderAMD64.image m
  /-- The functions for the proof of work. -/
  work : Linked G.p BtcdWorkAMD64.image m
  /-- The functions for times. -/
  time : Linked G.p BtcdTimeAMD64.image m

end BtcLean.Impl.ISA.X86.Chain
