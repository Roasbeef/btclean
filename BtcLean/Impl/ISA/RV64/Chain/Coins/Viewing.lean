import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Saved

/-!
# A function with a frame that asks a coin view many times

Between two calls the function knows its frame and the view. The frame is that of the
functions for the signature operations.

Checked claims:

* `Viewing.access`: the state after a call that may change the view.
* `Viewing.beside`: the state after a call that leaves the view alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {cell v : Word}
  {r : Nat → Word} {coins : UtxoSet} {S : Word × Nat} {F F' F'' T : List (Word × Nat)}
  {spent k : Nat} {m heap out : Memory}

/-- The frame of the function and the view at `v`. The function uses the stack `S`. -/
structure Viewing (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (S : Word × Nat) (v : Word) (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory)
    (spent : Nat) (F' : List (Word × Nat)) (heap : Memory) : Prop
    extends Watching V S v coins F m spent F' heap where
  /-- The frame is a part of the stack. -/
  frame : Part (r 2 - 104#64, 104) S
  /-- The frame. -/
  saved : InputSaved p lib cell r heap

/-- The stack is apart from the view. -/
theorem Viewing.away (h : Viewing V lib cell r S v coins F m spent F' heap) :
    ∀ f ∈ F', Apart f S := h.toWatching.away

/-- The stack is in use. -/
theorem Viewing.mine (h : Viewing V lib cell r S v coins F m spent F' heap) :
    H.Owned heap S.1 S.2 := h.toWatching.mine

/-- A call that may change the view. -/
theorem Viewing.access (h : Viewing V lib cell r S v coins F m spent F' heap)
    (step : Through H (V.room v) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'')
    (view : V.holds v coins F'' out)
    (parts : ∀ q ∈ T, Part q S ∧ Apart q (r 2 - 104#64, 104)) :
    Viewing V lib cell r S v coins F m (spent + k) F'' out where
  toWatching := h.toWatching.access step same grown view fun q mem => (parts q mem).1
  frame := h.frame
  saved := h.saved.copied same (h.toWatching.copy step h.frame fun q mem => (parts q mem).2)

/-- A call that leaves the view alone. -/
theorem Viewing.beside (h : Viewing V lib cell r S v coins F m spent F' heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, Part q S ∧ Apart q (r 2 - 104#64, 104)) :
    Viewing V lib cell r S v coins F m (spent + k) F' out where
  toWatching := h.toWatching.beside step same fun q mem => (parts q mem).1
  frame := h.frame
  saved := h.saved.copied same (h.toWatching.copy step.plain h.frame fun q mem =>
    (parts q mem).2)

/-- A larger number of requests. -/
theorem Viewing.less (h : Viewing V lib cell r S v coins F m spent F' heap) (le : spent ≤ k) :
    Viewing V lib cell r S v coins F m k F' heap := { h with toWatching := h.toWatching.less le }

end BtcLean.Impl.ISA.RV64.Chain
