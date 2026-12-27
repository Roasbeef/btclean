import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # A coin view on top of the set of coins
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A function has a view on top of the set of coins of the node. -/
structure CoinLayer where
  /-- The address of the view. -/
  place : Word
  /-- The view shows the coins after this chain. There is no such chain after a block that has
  failed. -/
  chain : Option (List Word)

end BtcLean.Impl.ISA.RV64.Chain
