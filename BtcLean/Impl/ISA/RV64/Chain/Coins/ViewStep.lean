import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Through

/-!
# A step of a view with the ranges before and after

A function of a coin view may take new memory for the view and return other memory. Its step has
the ranges `F` before and the ranges `F'` after.

Checked claims:

* `ViewStep.trans`: two steps in a row are a step.
* `ViewStep.beside`: a step that leaves the view alone is a step of the view.
* `ViewStep.wider`: other ranges next to those of the view.
* `ViewStep.point`: an outpoint of the caller keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A step of a view with the room `R`. The view had the ranges `F` and has the ranges `F'` now.
The step has also changed the ranges `S`. -/
structure ViewStep (p : Permissions) (H : Heap (Data p)) (R : Memory → Nat → Prop)
    (F S : List (Word × Nat)) (c : Nat) (m : Memory) (F' : List (Word × Nat))
    (heap : Memory) : Prop where
  /-- What has changed. -/
  through : Through H R F S c m heap
  /-- New ranges of the view were not in use. -/
  spread : Spread H m F F'
  /-- Bytes that the program cannot write have their old values. -/
  still : Frozen p m heap

variable {p : Permissions} {H : Heap (Data p)} {R : Memory → Nat → Prop}
  {F F' F'' S T : List (Word × Nat)} {c d n : Nat} {a : Word} {m mid heap : Memory}

/-- Nothing has happened. -/
theorem ViewStep.refl : ViewStep p H R F S 0 m F m :=
  ⟨⟨.refl, fun _ own _ => own, fun _ _ _ _ live _ => live, fun _ all => all⟩, .refl, .refl⟩

/-- Two steps in a row. -/
theorem ViewStep.trans (h : ViewStep p H R F S c m F' mid) (k : ViewStep p H R F' T d mid F'' heap)
    (inside : ∀ q ∈ T, (∃ r ∈ F ++ S, Part q r) ∨ Unused H m q) :
    ViewStep p H R F S (c + d) m F'' heap :=
  ⟨h.through.join k.through h.spread inside, h.spread.trans h.through k.spread,
    h.still.trans k.still⟩

/-- A step that leaves the view alone. -/
theorem ViewStep.beside (step : Since H [] S c m heap) (same : Frozen p m heap)
    (room : ∀ k, R m (k + c) → R heap k) : ViewStep p H R F S c m F heap :=
  ⟨step.beside room, .refl, same⟩

/-- A step that costs less. -/
theorem ViewStep.less (h : ViewStep p H R F S c m F' heap) (less : ∀ m k, R m (k + 1) → R m k)
    (le : c ≤ d) : ViewStep p H R F S d m F' heap := { h with through := h.through.less less le }

/-- Larger ranges. -/
theorem ViewStep.parts (h : ViewStep p H R F S c m F' heap) (inside : ∀ q ∈ S, ∃ r ∈ T, Part q r) :
    ViewStep p H R F T c m F' heap := { h with through := h.through.parts inside }

/-- Other ranges next to those of the view, which do not change. -/
theorem ViewStep.wider {G : List (Word × Nat)} (h : ViewStep p H R F S c m F' heap) :
    ViewStep p H R (F ++ G) S c m (F' ++ G) heap where
  through := h.through.view (fun f mem => ⟨f, List.mem_append_left _ mem, .refl⟩)
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  spread := fun x own out => outside_iff.mpr fun f mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (h.spread x own (outside_iff.mpr fun g at_ =>
        outside_iff.mp out g (List.mem_append_left _ at_))) f mem
    · exact outside_iff.mp out f (List.mem_append_right _ mem)
  still := h.still

/-- A range in use that is apart from the view and from the other changes keeps its bytes. -/
theorem ViewStep.copy (h : ViewStep p H R F S c m F' heap) (own : H.Owned m a n)
    (off : ∀ q ∈ F ++ S, Apart q (a, n)) : Copy m heap a a n := h.through.copy own off

/-- It stays in use and is apart from the new ranges. -/
theorem ViewStep.stays (h : ViewStep p H R F S c m F' heap) (own : H.Owned m a n)
    (off : ∀ f ∈ F, Apart f (a, n)) : H.Owned heap a n ∧ ∀ f ∈ F', Apart f (a, n) :=
  ⟨h.through.owned own off, h.spread.apart own off⟩

/-- An outpoint that the caller has given to the function. The program never writes it, or it is
apart from the view. -/
theorem ViewStep.point {o : OutPoint} (h : ViewStep p H R F S c m F' heap)
    (point : OutPointAt p a o m) (still : Fixed p.writable (a, 36) ∨ H.Owned m a 36 ∧
      ∀ q ∈ F ++ S, Apart q (a, 36)) : OutPointAt p a o heap ∧
    (Fixed p.writable (a, 36) ∨ H.Owned heap a 36 ∧ ∀ q ∈ F' ++ S, Apart q (a, 36)) := by
  rcases still with fixed | ⟨own, off⟩
  · exact ⟨point.copied (fixed_copy h.still fixed), .inl fixed⟩
  · obtain ⟨stay, away⟩ := h.stays own fun f mem => off f (List.mem_append_left _ mem)
    exact ⟨point.copied (h.copy own off), .inr ⟨stay, List.forall_mem_append.mpr
      ⟨away, fun q mem => off q (List.mem_append_right _ mem)⟩⟩⟩

/-- One more range in front of those of the view, which does not change. -/
theorem ViewStep.front (h : ViewStep p H R F S c m F' heap) :
    ViewStep p H R (q :: F) S c m (q :: F') heap where
  through := h.through.view (fun f mem => ⟨f, .tail _ mem, .refl⟩)
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  spread := fun x own out => by
    have out := outside_iff.mp out
    refine outside_iff.mpr fun f mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact out _ (.head _)
    · exact outside_iff.mp (h.spread x own (outside_iff.mpr fun g at_ => out g (.tail _ at_))) f mem
  still := h.still

end BtcLean.Impl.ISA.RV64.Chain
