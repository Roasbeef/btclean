import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # The storage of a new block between two calls

  A structure btcutil.Block has fields for hashes that btcd computes only once. The function
  maybeAcceptBlock may write them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The new block is at `x`. The structures btcutil.Tx are at `bs`, and the ranges `hs` have the
stored hashes. The map of the block index is in the ranges `ms`, and `rs` has the storage of the
best chain. -/
structure BlockStore (G : Program) (x : Word) (bs : List Word) (hs ms rs : List (Word × Nat)) :
    Prop where
  /-- The storage of the block is not on the stack. -/
  off : ∀ r ∈ blockRanges x bs hs, Off G r
  /-- The block does not meet the map. -/
  far : ∀ r ∈ boxCells bs ++ hs, Away r ms
  /-- It does not meet the storage of the best chain. -/
  far' : ∀ r ∈ boxCells bs ++ hs, Away r rs
  /-- The structures btcutil.Tx do not meet. -/
  pairs : (boxCells bs).Pairwise Apart
  /-- They do not meet the hashes. -/
  away : ∀ r ∈ boxCells bs, Away r hs

end BtcLean.Impl.ISA.RV64.Chain
