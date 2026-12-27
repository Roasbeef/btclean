import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import Mathlib.Data.Finmap

/-!
  # The maps with the states of the deployments in memory

  btcd keeps the state of a deployment for the last block of each period. The key is
  the hash of this block. The proofs do not look inside these maps. They only use a
  relation between the memory and the contents.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- How the runtime stores a map from hashes to states. -/
structure StateView where
  /-- The map at `p` lies in the ranges `ms` and has the entries `c`. -/
  holds : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (c : Finmap fun _ : List (BitVec 8) => Nat) → Prop
  /-- One more key takes at most this much from the heap for a map with `n` keys. -/
  total : Nat → Nat

end BtcLean.Impl.ISA.RV64.Go
