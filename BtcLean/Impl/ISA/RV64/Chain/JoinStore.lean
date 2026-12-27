import BtcLean.Impl.ISA.RV64.Chain.HoldGrant
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # The storage of a new block

  The function maybeAcceptBlock reads the caches of the transactions and the map of the block
  index at first. The function checkBlockContext fills the caches.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The new block is at `x`. The structures btcutil.Tx are at `bs`, and the ranges `hs` have the
stored hashes. The map of the block index is in the ranges `ms`, and `rs` has the storage of the
best chain. -/
structure JoinStore (G : Program) (S : Given) (H : HoldSite) (x : Word) (bs : List Word)
    (hs ms rs : List (Word × Nat)) : Prop where
  /-- The function may write the storage of the block. -/
  grants : Grants G S H (boxCells bs ++ hs)
  /-- It reads the map. -/
  kept : ∀ r ∈ ms, r ∈ H.kept
  /-- It has got this storage from its caller. -/
  first : ∀ r ∈ blockRanges x bs hs, r ∈ H.old
  /-- The structure is not on the stack. -/
  off : Off G (x + 8#64, 64)
  /-- The map is not on the stack. -/
  offs : ∀ r ∈ ms, Off G r
  /-- The block does not meet the map. -/
  far : ∀ r ∈ boxCells bs ++ hs, Away r ms
  /-- It does not meet the storage of the best chain. -/
  far' : ∀ r ∈ boxCells bs ++ hs, Away r rs
  /-- The structures btcutil.Tx do not meet. -/
  pairs : (boxCells bs).Pairwise Apart
  /-- They do not meet the hashes. -/
  away : ∀ r ∈ boxCells bs, Away r hs

end BtcLean.Impl.ISA.RV64.Chain
