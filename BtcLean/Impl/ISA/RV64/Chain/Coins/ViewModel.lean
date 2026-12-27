import BtcLean.Chainstate.UtxoSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Through

/-!
# A model of coin views, as their callers see them

`CCoinsViewCache` answers questions about the set of unspent outputs. Its callers
rely on a few facts only: the view stands for a set of coins, its bytes lie in some
ranges in use, and a step that leaves those ranges alone keeps the view. The view may
need more memory in later calls, and it has a largest number of entries. Its room says
how much its callers may still do. The class has virtual functions, and the compiled
code compares one of them with `HaveCoin` of the cache.

A model is for one program: it names the static coin object of the program and its
function `HaveCoin`. The programs for RV64 and x86-64 use the same class.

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

/-- The coin object at `a` shows the result of a lookup. The object and the script
lie in the ranges `F` of the view. -/
def CoinShown (p : Permissions) (H : Heap (Data p)) (F : List (Word × Nat)) (a : Word)
    (found : Option Coin) (m : Memory) : Prop :=
  (∃ f ∈ F, Part (a, 48) f) ∧ match found with
    | none => Shown p.readable 8 (a, 48) ∧ H.Owned m a 48 ∧ readLE m a 8 = spentValue
    | some coin => ∃ s, CoinAt p H a coin s m ∧
        ∃ f ∈ F, Part (s, coin.output.scriptPubKey.code.val.length) f

/-- A representation of coin views in the memory of a program. The static coin object
`coinEmpty` is at `missing`, and `CCoinsViewCache::HaveCoin` is at `haveCoin`. -/
structure ViewModel (missing haveCoin : Word) (p : Permissions) (H : Heap (Data p)) where
  /-- The view at this address stands for this set. Its bytes lie in the ranges. -/
  holds : Word → UtxoSet → List (Word × Nat) → Memory → Prop
  /-- The ranges are in use. -/
  taken : ∀ {v coins F m}, holds v coins F m → ∀ f ∈ F, H.Owned m f.1 f.2
  /-- The view survives a step that leaves its ranges alone. -/
  after : ∀ {v coins F gone T k m heap}, holds v coins F m → Since H gone T k m heap →
    Frozen p m heap → (∀ g ∈ gone, 0 < g.2) → (∀ q ∈ gone ++ T, ∀ f ∈ F, Apart q f) →
    holds v coins F heap
  /-- The number of further requests, with the calls for the view. It leaves out what the
  view keeps for itself. -/
  room : Word → Memory → Nat → Prop
  /-- A room includes every smaller one. -/
  room_less : ∀ {v m} k, room v m (k + 1) → room v m k
  /-- The callers may use it for requests of their own. -/
  room_heap : ∀ {v m k}, room v m k → H.room m k
  /-- A step that leaves the ranges alone uses up what it requests. -/
  room_after : ∀ {v coins F gone T c m heap}, holds v coins F m → Since H gone T c m heap →
    Frozen p m heap → (∀ g ∈ gone, 0 < g.2) → (∀ q ∈ gone ++ T, ∀ f ∈ F, Apart q f) →
    ∀ k, room v m (k + c) → room v heap k
  /-- The static object `coinEmpty` shows a missing coin. -/
  empty : ∀ {v coins F m}, holds v coins F m → CoinShown p H F missing none m
  /-- The virtual function `HaveCoin` of the view is that of `CCoinsViewCache`. -/
  virtual : ∀ {v coins F m}, holds v coins F m → ∃ t, Shown p.readable 8 (v, 8) ∧
    readLE m v 8 = t ∧ Shown p.readable 8 (t + 8#64, 8) ∧
    readLE m (t + 8#64) 8 = haveCoin
  /-- The room that one call for a coin may take. -/
  cost : Nat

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
