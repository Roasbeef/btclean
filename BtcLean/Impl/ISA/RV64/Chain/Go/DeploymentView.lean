import BtcLean.Impl.ISA.RV64.Chain.Go.Returned

/-!
  # Where btcd keeps its answers about deployments

  `deploymentState` keeps the states that it has found. The callers of the function only need to
  know the ranges in the memory and the cost.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- How the function stores its answers. -/
structure DeploymentView where
  /-- The maps and the lock lie in the ranges `ds`. -/
  holds : (m : Memory) → (ds : List (Word × Nat)) → Prop
  /-- One call takes at most this much from the heap. -/
  cost : Nat
  /-- One call needs at most this much of the stack. -/
  deep : Nat

end BtcLean.Impl.ISA.RV64.Go
