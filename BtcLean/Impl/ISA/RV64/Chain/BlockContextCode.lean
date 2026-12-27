import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.RV64.Chain.BtcdSerializedHeight
import BtcLean.Impl.ISA.RV64.Chain.WitnessCode

/-!
  # The code for btcd's checkBlockContext

  The function calls the check of the header, the check of the coinbase height and the check
  of the witness commitment. They come from ten images of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `checkBlockContext` are loaded. -/
structure BlockContextCode (G : Program) (m : Memory) : Prop where
  /-- The jumps between distant functions. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions for the work of a block. -/
  work : Linked G.p BtcdWorkRV64.image m
  /-- The functions for a header. -/
  header : Linked G.p BtcdHeaderRV64.image m
  /-- The functions for a header behind other blocks. -/
  context : Linked G.p BtcdContextRV64.image m
  /-- The functions for the checkpoints. -/
  points : Linked G.p BtcdCheckpointRV64.image m
  /-- The functions for the time. -/
  time : Linked G.p BtcdTimeRV64.image m
  /-- The functions for a block behind other blocks. -/
  block : Linked G.p BtcdBlockContextRV64.image m
  /-- The functions for the witness commitment. -/
  witness : Linked G.p BtcdWitnessRV64.image m
  /-- The functions for the merkle tree. -/
  merkle : Linked G.p BtcdMerkleRV64.image m
  /-- The functions for sizes. -/
  sizes : Linked G.p BtcdSizesRV64.image m

end BtcLean.Impl.ISA.RV64.Chain
