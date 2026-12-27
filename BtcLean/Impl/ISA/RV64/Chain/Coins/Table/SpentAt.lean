import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt

/-!
# A spent coin in memory

`Coin::Clear` marks a coin as spent with the amount minus one and removes its script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The object at `a` shows a spent coin. Its script is empty. -/
structure SpentAt (a : Word) (m : Memory) : Prop where
  /-- The amount. -/
  value : readLE m a 8 = spentValue
  /-- The size of the script. -/
  size : readLE m (a + 36#64) 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
