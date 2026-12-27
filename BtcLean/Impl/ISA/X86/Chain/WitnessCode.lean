import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The code for btcd's ValidateWitnessCommitment on x86-64

  The check of the witness commitment runs functions from three images of the
  program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `ValidateWitnessCommitment` are loaded. -/
structure WitnessCode (G : Program) (m : Memory) : Prop where
  /-- The functions for the witness commitment. -/
  witness : Linked G.p BtcdWitnessAMD64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesAMD64.image m

end BtcLean.Impl.ISA.X86.Chain
