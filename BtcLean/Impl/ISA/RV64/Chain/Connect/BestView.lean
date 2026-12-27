import BtcLean.Impl.ISA.BlockImages.CoreLinksRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView

/-!
# The best block of a coin view

A coin view knows the hash of the block whose coins it has. `ConnectBlock` asks for it at the start
and sets it at the end.

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- A representation of the best block for the coin views `V`. -/
structure BestView {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) where
  /-- The view at this address, with these ranges, belongs to the block with this hash. -/
  best : Word → Hash256 → List (Word × Nat) → Memory → Prop
  /-- This is still true after a step that leaves the ranges alone. -/
  after : ∀ {v x coins F gone T k m heap}, best v x F m → V.holds v coins F m →
    Since H gone T k m heap → Frozen p m heap → (∀ g ∈ gone, 0 < g.2) →
    (∀ q ∈ gone ++ T, ∀ f ∈ F, Apart q f) → best v x F heap
  /-- The virtual function `GetBestBlock` of the view is that of `CCoinsViewCache`. -/
  virtual : ∀ {v coins F m}, V.holds v coins F m → ∃ t, Shown p.readable 8 (v, 8) ∧
    readLE m v 8 = t ∧ Shown p.readable 8 (t + 16#64, 8) ∧
    readLE m (t + 16#64) 8 = coreRV64GetBestBlockBase

end BtcLean.Impl.ISA.RV64.Chain
