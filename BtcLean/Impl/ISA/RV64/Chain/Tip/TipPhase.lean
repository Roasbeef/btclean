import BtcLean.Impl.ISA.RV64.Chain.Tip.CoinLayer
import BtcLean.Impl.ISA.RV64.Chain.Tip.HeldBlock

/-!
  # The phases of a change of the tip in Core
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- What `ConnectTip` and `DisconnectTip` have done so far. For a while the set of coins belongs to
another chain than the active one. -/
structure TipPhase where
  /-- The set of coins of the node has the coins after this chain. -/
  coins : List Word
  /-- The view on top of the set of coins. -/
  layer : Option CoinLayer
  /-- The block in hand. -/
  held : Option HeldBlock
  /-- The transactions that a list of the program keeps in memory. -/
  spare : List Word

end BtcLean.Impl.ISA.RV64.Chain
