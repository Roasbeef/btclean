import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import Mathlib.Data.Finset.Basic

/-!
  # Where btcd keeps the best chain of full blocks

  The status of a block, the set of changed nodes, the view of the best chain and the
  coins change when the program connects a block. This module names their storage.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The storage of the best chain. -/
structure BestStore where
  /-- The array of the view. -/
  array : Word
  /-- It has room for this number of nodes. -/
  room : Nat
  /-- The status bytes of the nodes. -/
  status : List (Word × Nat)
  /-- The nodes that the database does not have yet. -/
  dirty : Finset Word
  /-- The ranges of the set of these nodes. -/
  marks : List (Word × Nat)
  /-- The ranges of the coins. -/
  coins : List (Word × Nat)

/-- All these ranges. -/
def BestStore.ranges (s : BestStore) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: (s.status ++ (s.marks ++ s.coins))

end BtcLean.Impl.ISA.RV64.Chain
