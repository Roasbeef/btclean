import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes

/-!
  # A block that waits in btcd's orphan pool

  Checked claims: none. This module has the parts of such a block in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide Go

/-- A block that waits for its parent: the address of its structure btcutil.Block, the block, the
structures btcutil.Tx of its transactions and the ranges of the stored hashes. -/
structure Orphan where
  /-- The structure btcutil.Block. -/
  x : Word
  /-- The block. -/
  block : BtcLean.Block
  /-- The structures btcutil.Tx. -/
  txs : List Word
  /-- The ranges of the stored hashes. -/
  hashes : List (Word × Nat)

/-- The fields of the block that btcd may change. -/
abbrev Orphan.field (o : Orphan) : Word × Nat := (o.x + 8#64, 64)

/-- The structures of the transactions and the stored hashes. -/
abbrev Orphan.cells (o : Orphan) : List (Word × Nat) := boxCells o.txs ++ o.hashes

end BtcLean.Impl.ISA.RV64.Chain
