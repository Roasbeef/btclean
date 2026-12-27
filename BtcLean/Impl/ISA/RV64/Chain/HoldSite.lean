import BtcLean.Impl.ISA.RV64.Chain.Go.Activation

/-!
  # A function that works on the best chain of btcd

  The functions of a reorganization own the view of the best chain, the block index and the
  coins. This structure has the values that stay the same while such a function runs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

/-- The fixed values of a running function. -/
structure HoldSite where
  /-- The entry of the function. -/
  entry : Activation
  /-- The storage of the best chain at the entry. -/
  old : List (Word × Nat)
  /-- Ranges that the function reads and that no call changes. -/
  kept : List (Word × Nat)
  /-- A memory with their bytes. -/
  base : Memory
  /-- The BlockChain. -/
  b : Word
  /-- The block index. -/
  i : Word
  /-- The view of the best chain. -/
  v : Word
  /-- The stack pointer. -/
  sp : Word

end BtcLean.Impl.ISA.RV64.Chain
