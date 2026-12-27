import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # What btcd knows about blocks and coins

  btcd keeps the coins of the best chain in a cache and in the database. While it
  connects or removes a block, it also has the block, a UtxoViewpoint and the coins
  that the block has spent in memory. This structure says what these objects stand
  for. It has no addresses of their parts.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The contents of the coin cache, of the database and of the objects that belong
to a block. -/
structure CoinState where
  /-- The blocks of the best chain without the genesis block. The newest one comes
  first. -/
  chain : List BtcLean.Block
  /-- The database has this block for the hash. -/
  stored : Hash256 → Option BtcLean.Block
  /-- The structure btcutil.Block at this address has the block and the height. -/
  blocks : Word → BtcLean.Block → Nat → Prop
  /-- The slice of SpentTxOut with this address and this length has the coins that the
  block has spent. -/
  spent : Word × Word → BtcLean.Block → Prop
  /-- The UtxoViewpoint at the address shows the coins behind these blocks. -/
  view : Option (Word × List BtcLean.Block)
  /-- The view has an entry for each coin from outside the block that this block
  spends. -/
  inputs : Option BtcLean.Block
  /-- The cache has the coins behind this block already, but the block is not part of
  the best chain yet. -/
  ahead : Option BtcLean.Block
  /-- This bounds the number of blocks, and the number of entries in the cache and in
  the view. -/
  count : Nat

end BtcLean.Impl.ISA.RV64.Go
