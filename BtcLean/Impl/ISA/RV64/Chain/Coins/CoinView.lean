import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewModel

/-!
# A coin view of the RV64 program

The module has the two addresses that the model of coin views needs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)

/-- The static coin object `coinEmpty` that stands for a missing coin. -/
abbrev emptyCoinAddress : Word := 13696976#64

/-- A representation of coin views in memory. -/
abbrev CoinView (p : Permissions) (H : Heap (Data p)) :=
  ViewModel emptyCoinAddress coreRV64HaveCoinBase p H

end BtcLean.Impl.ISA.RV64.Chain
