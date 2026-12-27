import BtcLean.Chainstate.UtxoSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.HeldScript

/-!
# The view below a coin cache

A coin cache asks another view for the coins that it does not have. It knows this view through the
virtual function `GetCoin` only. The view below is another cache or the database. The facts here
are those that the cache needs: the view stands for a set of coins, its bytes lie in some ranges,
and a step that leaves the ranges alone keeps the view.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A representation in memory of the views below a cache. -/
structure CoinBase (p : Permissions) (H : Heap (Data p)) where
  /-- The view at this address stands for this set. Its bytes lie in the ranges. -/
  holds : Word → UtxoSet → List (Word × Nat) → Memory → Prop
  /-- The ranges are in use. -/
  taken : ∀ {v coins F m}, holds v coins F m → ∀ f ∈ F, H.Owned m f.1 f.2
  /-- The view survives a step that leaves its ranges alone. The step may be one of another view
  with the ranges `S`. -/
  after : ∀ {v coins F S T k m heap}, holds v coins F m → Through H H.room S T k m heap →
    Frozen p m heap → (∀ q ∈ S ++ T, ∀ f ∈ F, Apart q f) → holds v coins F heap
  /-- The number of further requests, with the calls for the view. It leaves out what the
  view keeps for itself. -/
  room : Word → Memory → Nat → Prop
  /-- A room includes every smaller one. -/
  room_less : ∀ {v m} k, room v m (k + 1) → room v m k
  /-- The cache may use it for requests of its own. -/
  room_heap : ∀ {v m k}, room v m k → H.room m k
  /-- A step that leaves the ranges alone uses up what it requests. -/
  room_after : ∀ {v coins F S T c m heap}, holds v coins F m → Through H H.room S T c m heap →
    Frozen p m heap → (∀ q ∈ S ++ T, ∀ f ∈ F, Apart q f) → ∀ k, room v m (k + c) → room v heap k
  /-- The address of the virtual function `GetCoin` of the view. -/
  code : Word
  /-- The address is even. -/
  even : code.toNat % 2 = 0
  /-- The first word of the view leads to the table with this address. -/
  virtual : ∀ {v coins F m}, holds v coins F m → Shown p.readable 8 (v, 8) ∧
    Shown p.readable 8 (readLE m v 8, 8) ∧ readLE m (readLE m v 8) 8 = code
  /-- The room that one call for a coin may take. -/
  cost : Nat

end BtcLean.Impl.ISA.RV64.Chain
