import BtcLean.Impl.ISA.Changes

/-!
  # The node as `ActivateBestChain` of Core sees it

  The loop of `ActivateBestChain` does not look into the blocks or the coins. It asks the functions
  that it calls. So this file describes the node by an abstract state of type `σ` and a few facts
  about each state. `holds s cs m` says that the node is in the state `s` in the memory `m`, and
  that the program has references to the counters `cs` of blocks that it must give back.

  The predicates `dying`, `disposed` and `last` describe the three points of the code between the
  calls that give one reference back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- An abstract description of the node with states of type `σ`. -/
structure DriveModel (σ : Type) where
  /-- The node is in this state, and the program has references to these counters. -/
  holds : σ → List Word → Memory → Prop
  /-- The ranges of the node. -/
  parts : σ → List (Word × Nat)
  /-- The last entry of the active chain, or zero. -/
  tip : σ → Word
  /-- The entry that the program has chosen as the best candidate, or zero. -/
  best : σ → Word
  /-- The chain state is off. -/
  disabled : σ → Bool
  /-- The node was asked to stop. -/
  stop : σ → Bool
  /-- A number that bounds the steps that are left. -/
  rank : σ → Nat
  /-- The last reference to a block is gone, and the block must be dropped. -/
  dying : σ → Word → List Word → Memory → Prop
  /-- The block is dropped, and the counter of weak references is still in use. -/
  disposed : σ → Word → List Word → Memory → Prop
  /-- The counter has no user left, and the program must give it back. -/
  last : σ → Word → List Word → Memory → Prop

end BtcLean.Impl.ISA.RV64.Chain
