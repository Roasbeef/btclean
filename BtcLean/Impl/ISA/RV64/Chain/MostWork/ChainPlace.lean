import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree

/-!
  # The objects of Core's chain selection
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The objects of the chain selection, and the block index entries that it can meet. -/
structure ChainPlace where
  /-- The address of the `Chainstate`. -/
  state : Word
  /-- The address of the `BlockManager`. -/
  manager : Word
  /-- The address of the `ChainstateManager`. -/
  chainman : Word
  /-- The fixed fields of the entries. -/
  tree : BlockTree
  /-- The entries that the selection can meet. -/
  known : List Word

end BtcLean.Impl.ISA.RV64.Chain
