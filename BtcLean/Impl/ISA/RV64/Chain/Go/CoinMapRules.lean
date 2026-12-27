import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapView
import BtcLean.Impl.ISA.Symbolic.Spares
import Mathlib.Order.Monotone.Defs

/-!
  # What holds for each way to store a map from outpoints to addresses

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- What holds for each way to store a map from outpoints to addresses. -/
structure CoinMapRules (V : CoinMapView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- The number of keys is a bound. -/
  more : ∀ {m p ms f n n'}, V.holds m p ms f n → n ≤ n' → V.holds m p ms f n'
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms f n}, V.holds m p ms f n → (∀ s ∈ ms, Same s m m') → V.holds m' p ms f n

end BtcLean.Impl.ISA.RV64.Go
