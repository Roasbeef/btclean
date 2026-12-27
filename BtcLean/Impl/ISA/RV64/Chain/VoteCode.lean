import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The code for btcd's soft fork state

  The state of a soft fork needs functions from six images of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `deploymentState` are loaded. -/
structure VoteCode (G : Program) (m : Memory) : Prop where
  /-- The jumps between distant functions. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions for the state itself. -/
  votes : Linked G.p BtcdDeploymentRV64.image m
  /-- The functions of block nodes. -/
  header : Linked G.p BtcdHeaderRV64.image m
  /-- The functions of the block index. -/
  index : Linked G.p BtcdIndexRV64.image m
  /-- The functions for the proof of work. -/
  work : Linked G.p BtcdWorkRV64.image m
  /-- The functions for times. -/
  time : Linked G.p BtcdTimeRV64.image m

end BtcLean.Impl.ISA.RV64.Chain
