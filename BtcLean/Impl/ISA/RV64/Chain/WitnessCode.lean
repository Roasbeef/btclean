import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The code for btcd's ValidateWitnessCommitment

  The check of the witness commitment runs functions from four images of the
  program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `ValidateWitnessCommitment` are loaded. -/
structure WitnessCode (G : Program) (m : Memory) : Prop where
  /-- The jumps between distant functions. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions for the witness commitment. -/
  witness : Linked G.p BtcdWitnessRV64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleRV64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesRV64.image m

end BtcLean.Impl.ISA.RV64.Chain
