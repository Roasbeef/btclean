import BtcLean.Impl.ISA.RV64.Chain.Coins.Moving
import BtcLean.Impl.ISA.RV64.Chain.Connect.Entry
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches

/-!
# The state of `ConnectBlock` before its loop

The function has no blocks of its own yet, apart from the ranges `G`. It may change its stack, the
view, and the objects `S` of its caller.

Checked claims:

* `EarlyState.call`, `EarlyState.beside`, `EarlyState.stores`: the state survives calls and stores
  that leave the arguments, the saved registers and the caches for scripts alone.
* `early_calls`, `early_slots`, `early_locals`, `early_outside`: the ranges that a
  step may change.
* `EarlyState.copy`: other parts of the stack keep their bytes too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {cell : Word}
  {r : Nat → Word} {K : ScriptCaches p H} {S F F' F'' G T : List (Word × Nat)} {m heap out : Memory}
  {coins coins' : UtxoSet} {spent k : Nat}

/-- The arguments and the saved registers, the view with the ranges `F'`, and the caches. -/
structure EarlyState (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (K : ScriptCaches p H) (S F : List (Word × Nat)) (m : Memory) (coins : UtxoSet) (spent : Nat)
    (F' G : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : ConnectEntry p lib cell r heap
  /-- The view and the memory that may differ. -/
  over : HandingOver V (connectStack r :: (K.ranges ++ S)) (r 14) coins F m spent F' G heap
  /-- The blocks are in use. -/
  mine : ∀ g ∈ G, H.Owned heap g.1 g.2
  /-- The caches for scripts. -/
  caches : K.holds heap
  /-- They are not on the stack. -/
  off : ∀ q ∈ K.ranges, Apart q (connectStack r)
  /-- The other objects are not on the stack and not in the caches. -/
  gaps : ∀ s ∈ S, Apart s (connectStack r) ∧ ∀ q ∈ K.ranges, Apart s q

/-- A range that a step before the loop may change. -/
def Early (r : Nat → Word) (S : List (Word × Nat)) (q : Word × Nat) : Prop :=
  Part q (connectStack r) ∧ (∀ z ∈ entryFixed r, Apart q z) ∨ ∃ s ∈ S, Part q s

private theorem early_apart {q z : Word × Nat} (part : Part q z)
    (gaps : ∀ y ∈ entryFixed r, Apart z y) (inside : Part z (connectStack r)) : Early r S q :=
  .inl ⟨part.trans inside, fun y mem => (gaps y mem).mono part⟩

/-- A range in the stack of the called functions or in the lowest words of the frame. -/
theorem early_calls {q : Word × Nat} (part : Part q (r 2 - 1051696#64, 1048600)) : Early r S q :=
  early_apart part (by
    unfold entryFixed
    rv_each ⟨by region, by region, by region, by region⟩) (by region)

/-- A range in the four words between the object and the option. -/
theorem early_slots {q : Word × Nat} (part : Part q (r 2 - 3088#64, 32)) : Early r S q :=
  early_apart part (by
    unfold entryFixed
    rv_each ⟨by region, by region, by region, by region⟩) (by region)

/-- A range among the other local objects, apart from the copy of the fourth argument. -/
theorem early_locals {q : Word × Nat} (part : Part q (r 2 - 3040#64, 2920))
    (off : Apart q (r 2 - 2920#64, 8) := by region) : Early r S q :=
  .inl ⟨part.trans (by region), by
    unfold entryFixed
    rv_each ⟨.mono (by region) part, .mono (by region) part, off, .mono (by region) part⟩⟩

/-- A range in an object of the caller. -/
theorem early_outside {q z : Word × Nat} (mem : z ∈ S) (part : Part q z) : Early r S q :=
  .inr ⟨z, mem, part⟩

/-- A part of the stack keeps its bytes when no changed range hits it. -/
theorem EarlyState.copy {q : Word × Nat} (h : EarlyState V lib cell r K S F m coins spent F' G heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (part : Part q (connectStack r))
    (away : ∀ t ∈ T, Apart t q ∨ ∃ s ∈ S, Part t s) : Copy heap out q.1 q.1 q.2 := by
  refine step.copy (taken_part (h.over.mine _ (.head _)) part) fun t mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact (h.over.away _ (.head _) t (List.mem_append_left _ mem)).mono_right part
  · rcases away t mem with off | ⟨s, inside, sub⟩
    · exact off
    · exact ((h.gaps s inside).1.mono sub).mono_right part

/-- The state after a call that may change the view. -/
theorem EarlyState.call (h : EarlyState V lib cell r K S F m coins spent F' G heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, Early r S q) :
    EarlyState V lib cell r K S F m coins' (spent + k) F'' G out where
  saved := h.saved.copied same fun q mem => h.copy step (by
    revert q
    unfold entryFixed
    rv_each ⟨by region, by region, by region, by region⟩) fun t inside => (parts t inside).imp_left
      fun both => both.2 q mem
  over := by
    have := h.over.move (B := []) step same (by rwa [List.append_nil]) view (fun q mem => ?_)
      h.mine (by simp)
    · rwa [List.append_nil] at this
    rcases parts q mem with ⟨part, -⟩ | ⟨s, inside, part⟩
    · exact ⟨_, List.mem_append_right _ (.head _), part⟩
    · exact ⟨s, List.mem_append_right _ (.tail _ (List.mem_append_right _ inside)), part⟩
  mine g mem := by
    refine step.owned (h.mine g mem) fun f inside => ?_
    exact h.over.gap g mem f inside
  caches := K.after h.caches same fun q mem => by
    have stack : q ∈ connectStack r :: (K.ranges ++ S) := .tail _ (List.mem_append_left _ mem)
    refine step.copy (h.over.mine q stack) fun t hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact h.over.away q stack t (List.mem_append_left _ hit)
    · rcases parts t hit with ⟨part, -⟩ | ⟨s, inside, part⟩
      · exact ((h.off q mem).symm).mono part
      · exact ((h.gaps s inside).2 q mem).mono part
  off := h.off
  gaps := h.gaps

/-- The state after a step that leaves the view alone. -/
theorem EarlyState.beside (h : EarlyState V lib cell r K S F m coins spent F' G heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out) (parts : ∀ q ∈ T, Early r S q) :
    Through H (V.room (r 14)) F' T k heap out ∧
      EarlyState V lib cell r K S F m coins (spent + k) F' G out := by
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases parts q (by simpa using mem) with ⟨part, -⟩ | ⟨s, own, part⟩
    · exact ((h.over.away _ (.head _) f (List.mem_append_left _ inside)).mono_right part).symm
    · exact ((h.over.away s (.tail _ (List.mem_append_right _ own)) f
        (List.mem_append_left _ inside)).mono_right part).symm
  have through : Through H (V.room (r 14)) F' T k heap out :=
    step.beside (V.room_after h.over.view step same (by simp) clear)
  exact ⟨through, h.call through same .refl (V.after h.over.view step same (by simp) clear) parts⟩

/-- The state after stores. -/
theorem EarlyState.stores (h : EarlyState V lib cell r K S F m coins spent F' G heap)
    (stores : Changes T heap out) (same : Frozen p heap out) (parts : ∀ q ∈ T, Early r S q) :
    Through H (V.room (r 14)) F' T 0 heap out ∧
      EarlyState V lib cell r K S F m coins spent F' G out :=
  h.beside (k := 0) (.changes stores fun q mem => by
    rcases parts q mem with ⟨part, -⟩ | ⟨s, own, part⟩
    · exact taken_part (h.over.mine _ (.head _)) part
    · exact taken_part (h.over.mine s (.tail _ (List.mem_append_right _ own))) part) same parts

end BtcLean.Impl.ISA.RV64.Chain
