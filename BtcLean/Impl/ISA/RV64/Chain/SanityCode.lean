import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The code for btcd's checkBlockSanity

  The check of a block runs functions from eight images of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `checkBlockSanity` are loaded. -/
structure SanityCode (G : Program) (m : Memory) : Prop where
  /-- The jumps between distant functions. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The checks of transactions and blocks. -/
  sanity : Linked G.p BtcdSanityRV64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesRV64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleRV64.image m
  /-- The functions that count signature operations. -/
  sigOps : Linked G.p BtcdSigOpsRV64.image m
  /-- The checks of headers. -/
  header : Linked G.p BtcdHeaderRV64.image m
  /-- The functions for the proof of work. -/
  work : Linked G.p BtcdWorkRV64.image m
  /-- The functions for times. -/
  time : Linked G.p BtcdTimeRV64.image m

end BtcLean.Impl.ISA.RV64.Chain
