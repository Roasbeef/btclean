import BtcLean.Impl.ISA.X86.Chain.Disconnect.Ground

/-!
# The state of `DisconnectBlock` between two steps

`DisconnectBlock` changes the view, returns blocks and writes its own frame and those of the
functions that it calls. The words of its frame that the loops need stay the same.

Checked claims:

* `Walk.step`: a step of the view or of a callee keeps the state.
* `Walk.absorb`: so does a step that takes new blocks into the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through Unused)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {V : CoinView p H} {r : Nat → Word}
  {v : Word} {F₀ F F' T : List (Word × Nat)} {coins coins' : UtxoSet}
  {m₀ m heap : Memory} {c d : Nat}

/-- A step that writes a word with the value that it has changes nothing. -/
theorem eq_of_rewrite {w : Word} (h : Changes [(w, 8)] m heap)
    (same : readLE heap w 8 = readLE m w 8) : heap = m := by
  funext x
  by_cases hit : Hits (w, 8) x
  · obtain ⟨j, lt, eq⟩ := hit.offset
    have one := readLE_byte heap w (w := 8) (i := j) (by decide) lt
    have two := readLE_byte m w (w := 8) (i := j) (by decide) lt
    have at_ : x = w + Tokenizer.word j := eq.symm
    rw [same, two] at one
    rw [at_]
    exact one.symm
  · exact h _ (outside_iff.mpr fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact hit)

/-- Since the call, only the view and the stack have changed, at the cost `c`. The view at
`v` stands for the set `coins` now. -/
structure Walk (V : CoinView p H) (r : Nat → Word) (v : Word) (F₀ : List (Word × Nat))
    (m₀ : Memory) (c : Nat) (F : List (Word × Nat)) (coins : UtxoSet) (m : Memory) : Prop where
  /-- What has changed. -/
  through : Through H (V.room v) F₀ [disconnectStack r] c m₀ m
  /-- The ranges of the view. -/
  spread : Spread H m₀ F₀ F
  /-- The view. -/
  view : V.holds v coins F m
  /-- The constants and the code. -/
  same : Frozen (user p) m₀ m

/-- The stack is still in use. -/
theorem Walk.taken (ground : Ground p H r F₀ m₀) (h : Walk V r v F₀ m₀ c F coins m) :
    H.Owned m (r 4 - 66072#64) 66080 :=
  h.through.owned ground.taken ground.off

/-- The view is still apart from the stack. -/
theorem Walk.off (ground : Ground p H r F₀ m₀) (h : Walk V r v F₀ m₀ c F coins m) :
    ∀ f ∈ F, Apart f (r 4 - 66072#64, 66080) :=
  h.spread.apart ground.taken ground.off

/-- A step of the view or of a callee. It may change the view and parts of the stack. -/
theorem Walk.step (h : Walk V r v F₀ m₀ c F coins m) (step : Through H (V.room v) F T d m heap)
    (spread : Spread H m F F') (view : V.holds v coins' F' heap) (frozen : Frozen (user p) m heap)
    (inside : ∀ q ∈ T, Part q (disconnectStack r)) :
    Walk V r v F₀ m₀ (c + d) F' coins' heap where
  through := h.through.join step h.spread fun q mem =>
    .inl ⟨_, List.mem_append_right _ (.head _), inside q mem⟩
  spread := h.spread.trans h.through spread
  view := view
  same := h.same.trans frozen

/-- A step that takes the blocks `B` into the view. They were not in use at the call, so the
step may also write them. -/
theorem Walk.absorb {B : List (Word × Nat)} (h : Walk V r v F₀ m₀ c F coins m)
    (step : Through H (V.room v) (F ++ B) T d m heap) (new : ∀ b ∈ B, Unused H m₀ b)
    (spread : Spread H m (F ++ B) F') (view : V.holds v coins' F' heap)
    (frozen : Frozen (user p) m heap)
    (inside : ∀ q ∈ T, Part q (disconnectStack r) ∨ Unused H m₀ q) :
    Walk V r v F₀ m₀ (c + d) F' coins' heap :=
  have grown : Spread H m₀ F₀ (F ++ B) := fun x own out => outside_iff.mpr
    (List.forall_mem_append.mpr ⟨outside_iff.mp (h.spread x own out),
      fun b mem hit => new b mem x hit own⟩)
  { through := h.through.join step grown fun q mem => (inside q mem).imp
      (fun part => ⟨_, List.mem_append_right _ (.head _), part⟩) id
    spread := fun x own out => spread x (h.through.used x own out) (grown x own out)
    view := view
    same := h.same.trans frozen }

end BtcLean.Impl.ISA.X86.Chain
