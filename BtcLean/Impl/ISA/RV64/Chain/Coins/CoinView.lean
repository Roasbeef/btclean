import BtcLean.Chainstate.UtxoSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Through

/-!
# A coin view as its callers see it

`CCoinsViewCache` answers questions about the set of unspent outputs. Its callers
rely on three facts only: the view stands for a set of coins, its bytes lie in
some ranges in use, and a step that leaves those ranges alone keeps the view.

Checked claims:

* `CoinShown.after`: a coin that a view has given out survives steps that leave
  the ranges of the view alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a s : Word} {found : Option Coin}
  {F T gone : List (Word × Nat)} {k : Nat} {m heap : Memory}

/-- A representation of coin views in memory. -/
structure CoinView (p : Permissions) (H : Heap (Data p)) where
  /-- The view at this address stands for this set. Its bytes lie in the ranges. -/
  holds : Word → UtxoSet → List (Word × Nat) → Memory → Prop
  /-- The ranges are in use. -/
  taken : ∀ {v coins F m}, holds v coins F m → ∀ f ∈ F, H.Owned m f.1 f.2
  /-- The view survives a step that leaves its ranges alone. -/
  after : ∀ {v coins F gone T k m heap}, holds v coins F m → Since H gone T k m heap →
    Frozen p m heap → (∀ q ∈ gone ++ T, ∀ f ∈ F, Apart q f) → holds v coins F heap
  /-- The room that one call for a coin may take. -/
  cost : Nat

/-- The coin object at `a` shows the result of a lookup. The object and the script
lie in the ranges `F` of the view. -/
def CoinShown (p : Permissions) (H : Heap (Data p)) (F : List (Word × Nat)) (a : Word)
    (found : Option Coin) (m : Memory) : Prop :=
  (∃ f ∈ F, Part (a, 48) f) ∧ match found with
    | none => Shown p.readable 8 (a, 48) ∧ H.Owned m a 48 ∧ readLE m a 8 = spentValue
    | some coin => ∃ s, CoinAt p H a coin s m ∧
        ∃ f ∈ F, Part (s, coin.output.scriptPubKey.code.val.length) f

/-- The object survives a step that leaves the view alone. -/
theorem CoinShown.after (h : CoinShown p H F a found m) (step : Since H [] T k m heap)
    (off : ∀ q ∈ T, ∀ f ∈ F, Apart q f) : CoinShown p H F a found heap := by
  obtain ⟨⟨f, mem, part⟩, rest⟩ := h
  have one : ∀ q ∈ T, Apart q (a, 48) := fun q inside => (off q inside f mem).mono_right part
  refine ⟨⟨f, mem, part⟩, ?_⟩
  cases found with
  | none =>
    obtain ⟨shown, taken, value⟩ := rest
    have copy := step.copy taken one
    exact ⟨shown, step.owned taken, by rv_fact⟩
  | some coin =>
    obtain ⟨s, at_, g, mem', part'⟩ := rest
    exact ⟨s, at_.after step one fun q inside => (off q inside g mem').mono_right part', g, mem',
      part'⟩

end BtcLean.Impl.ISA.RV64.Chain
