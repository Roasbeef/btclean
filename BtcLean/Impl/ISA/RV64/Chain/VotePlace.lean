import BtcLean.Impl.ISA.BlockRules.SoftFork
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # What btcd's soft fork states depend on

  The states depend on the block index and on the parameters of the network. btcd keeps the
  states that it has found in one map for each soft fork.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Consensus BlockRules

/-- The rules for the soft forks and the places of their maps. -/
structure VotePlace where
  /-- `T H` is the chain of the index that ends with the block `H`. -/
  T : Hash256 → List BlockHeader
  /-- The parameters of the soft forks. -/
  F : Nat → SoftFork
  /-- The number of the blocks in a period. -/
  period : Nat
  /-- The number of the votes that a soft fork needs. -/
  threshold : Nat
  /-- The map of each soft fork. -/
  p : Nat → Word
  /-- The address of the index. -/
  i : Word
  /-- The index has at most this many blocks. -/
  size : Nat

/-- The index knows all blocks of the chain. -/
def VotePlace.Known (N : VotePlace) (l : List BlockHeader) : Prop :=
  ∀ s x t, l = s ++ x :: t → N.T x.hash = x :: t

/-- The soft fork `id` is active in the block behind the chain. -/
def VotePlace.Active (N : VotePlace) (id : Word) (l : List BlockHeader) : Prop :=
  (N.F id.toNat).state N.period N.threshold l = .active

end BtcLean.Impl.ISA.RV64.Chain
