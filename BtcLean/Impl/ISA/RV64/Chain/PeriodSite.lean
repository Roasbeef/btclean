import BtcLean.Impl.ISA.BlockRules.SoftFork
import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The places of btcd's loop over the periods

  `thresholdState` goes back over the periods of a chain and then computes the state of a soft
  fork for each of them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Consensus BlockRules

/-- The places and the numbers of a run of `thresholdState`. -/
structure PeriodSite where
  /-- The address of the chain object. -/
  b : Word
  /-- The address of the block index. -/
  i : Word
  /-- The address of the parameters of the fork. -/
  d : Word
  /-- The map with the known states. -/
  p : Word
  /-- The fork. -/
  F : SoftFork
  /-- The number of blocks in a period. -/
  period : Nat
  /-- The number of votes that the network asks for. -/
  threshold : Nat
  /-- The chains of the block index. -/
  T : Hash256 → List BlockHeader
  /-- The nodes of the block index. -/
  f : List (BitVec 8) → Word
  /-- The number of the nodes. -/
  n : Nat
  /-- The node of the last block of the last full period. -/
  a : Word
  /-- The chain that ends with this block. -/
  chain : List BlockHeader
  /-- The number of its periods. -/
  count : Nat
  /-- The map has at most this many states. -/
  limit : Nat
  /-- The run takes at most this much from the heap. -/
  cost : Nat
  /-- The ranges of the map at the start. -/
  old : List (Word × Nat)

/-- The state behind the end of the period that is `j` periods before the last one. -/
def PeriodSite.code (J : PeriodSite) (H : Hash256) : Nat :=
  stateCode (deploymentState (J.F.checker J.period J.threshold) J.F.speedy (J.T H))

end BtcLean.Impl.ISA.RV64.Chain
