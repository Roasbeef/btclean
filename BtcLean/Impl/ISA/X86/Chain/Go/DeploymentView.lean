import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Deployment
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The memory of btcd's answers about deployments on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- How the function stores its answers. -/
structure DeploymentView where
  /-- The maps and the lock lie in the ranges `ds`. -/
  holds : (m : Memory) → (ds : List (Word × Nat)) → Prop
  /-- One call takes at most this much from the heap. -/
  cost : Nat
  /-- One call needs at most this much of the stack. -/
  deep : Nat

end BtcLean.Impl.ISA.X86.Go
