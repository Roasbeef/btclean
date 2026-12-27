import BtcLean.Impl.ISA.RV64.Chain.Go.BigLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary
import BtcLean.Impl.ISA.RV64.Chain.UndoLibrary

/-!
  # What btcd's functions for the best chain need

  The runtime, the functions for large numbers, the maps, the database and the functions for the
  coins come together here. The proofs of these functions are separate.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The libraries for the functions connectBestChain and maybeAcceptBlock. The BlockChain is at
`b`. The methods `View` and `Update` of its database start at `g` and `w`. -/
structure BestLibs (G : Program) (V : IndexView) (C : CoinView) (b g w : Word) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The large numbers. -/
  big : BigLibrary G
  /-- The comparison of hashes. -/
  blocks : BlockLibrary G
  /-- The maps of the block index. -/
  index : IndexLibrary G V
  /-- The coins. -/
  coins : CoinLibrary G V C b
  /-- The functions that load, undo and remove a block. -/
  undo : UndoLibrary G V C b g
  /-- The functions that save a block. -/
  save : SaveLibrary G V C b w
  /-- The database can save the block index. -/
  works : ¬V.fails
  /-- The coin cache has all coins for a block that checkConnectBlock accepts. -/
  complete : ∀ l B, C.accepts (C.after l) B → C.exist (C.after l) B
  /-- A target has 256 bits. -/
  limit : C.pow.powLimit < 2 ^ 256

end BtcLean.Impl.ISA.RV64.Chain
