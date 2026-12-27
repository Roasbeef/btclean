import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import Mathlib.Data.Finset.Basic

/-!
  # Where btcd keeps the block index and the header chain

  The memory of the maps and of the view changes when they grow. This module
  names its parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The storage of the block index and of the view of the header chain. -/
structure HeaderStore where
  /-- The address of the node for the hash of a block. -/
  node : List (BitVec 8) → Word
  /-- The map has at most this number of keys. -/
  count : Nat
  /-- The ranges of the map. -/
  map : List (Word × Nat)
  /-- The nodes that the database does not have yet. -/
  dirty : Finset Word
  /-- The ranges of the set of these nodes. -/
  marks : List (Word × Nat)
  /-- The array of the view. -/
  array : Word
  /-- It has room for this number of nodes. -/
  room : Nat

/-- The ranges of the two maps and of the array. -/
def HeaderStore.ranges (s : HeaderStore) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: (s.map ++ s.marks)

end BtcLean.Impl.ISA.RV64.Chain
