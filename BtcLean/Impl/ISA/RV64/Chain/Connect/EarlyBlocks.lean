import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyHeld

/-!
# Blocks of `ConnectBlock` before its loop

The function requests two blocks before its loop: the data for the script checks and the entries of
the undo data.

Checked claims:

* `EarlyOpen.build`: everything outside the frame survives a step that requests blocks and changes
  the blocks of the function.
* `EarlyOpen.slot`: so does a part of the frame that the step does not change.
* `Slots.copied`: so do the words in the frame.
* `EarlyOpen.moved`, `EarlyOpen.stored`: both at once.
* `EarlyOpen.since`: stores to such places are a step of the heap.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G T new : List (Word × Nat)} {x : Option Hash256} {spent k : Nat}
  {m mid heap : Memory} {site : ConnectSite B K r pow s b e rest n c t F m}

/-- A part of the frame survives a step that changes other parts and the blocks `G`. -/
theorem EarlyOpen.slot {z : Word × Nat} (now : EarlyOpen site lib cell x spent F' G mid)
    (step : Since H [] T k mid heap) (part : Part z (connectStack r))
    (away : ∀ q ∈ T, Apart q z ∨ ∃ g ∈ G, Part q g) : Copy mid heap z.1 z.1 z.2 := by
  refine step.copy (taken_part (now.state.over.mine _ (.head _)) part) fun q mem => ?_
  rcases away q mem with off | ⟨g, inside, sub⟩
  · exact off
  · exact ((now.state.over.away _ (.head _) g (List.mem_append_right _ inside)).mono sub).mono_right
      part

/-- The step may request the blocks `new`. -/
theorem EarlyOpen.build (now : EarlyOpen site lib cell x spent F' G mid)
    (step : Since H [] T k mid heap) (same : Frozen p mid heap) (parts : ∀ q ∈ T, Early r G q)
    (blocks : ∀ g ∈ new, Unused H mid g ∧ H.Owned heap g.1 g.2) :
    EarlyOpen site lib cell none (spent + k) F' (G ++ new) heap := by
  have frame {z : Word × Nat} (mem : z ∈ entryFixed r) (part : Part z (connectStack r)) :
      Copy mid heap z.1 z.1 z.2 :=
    now.slot step part fun q hit => (parts q hit).imp_left fun both => both.2 z mem
  have over := now.state.over.beside (B := new) step same (fun q hit => ?_) now.state.mine
    fun g mem => (blocks g mem).1
  · have other {z : Word × Nat} (mem : z ∈ K.ranges ++ connectOutside r n)
        (gap : Apart z (connectStack r)) : Copy mid heap z.1 z.1 z.2 := by
      refine step.copy (now.state.over.mine z (.tail _ mem)) fun q hit => ?_
      rcases parts q hit with ⟨part, -⟩ | ⟨g, inside, part⟩
      · exact gap.symm.mono part
      · exact (now.state.over.away z (.tail _ mem) g (List.mem_append_right _ inside)).mono part
    have own {z : Word × Nat} (mem : z ∈ connectOutside r n) : H.Owned heap z.1 z.2 :=
      over.mine z (.tail _ (List.mem_append_right _ mem))
    refine ⟨⟨now.state.saved.copied same fun q mem => frame mem ?_, over, fun g mem => ?_,
      K.after now.state.caches same fun q mem => other (List.mem_append_left _ mem)
        (now.state.off q mem), now.state.off, now.state.gaps⟩,
      now.ready.after same (other (List.mem_append_right _ flags_outside)
        (site.gaps _ flags_outside).1) (other (List.mem_append_right _ verdict_outside)
          (site.gaps _ verdict_outside).1) (own flags_outside) (own verdict_outside), by simp⟩
    · revert q
      unfold entryFixed
      rv_each ⟨by region, by region, by region, by region⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact step.owned (now.state.mine g mem)
      · exact (blocks g mem).2
  · rcases parts q hit with ⟨part, -⟩ | ⟨g, inside, part⟩
    · exact ⟨_, List.mem_append_right _ (.head _), part⟩
    · exact ⟨g, List.mem_append_left _ inside, part⟩

/-- The words of the frame at some distances below the caller's stack pointer. -/
def Slots (r : Nat → Word) (words : List (Word × Word)) (heap : Memory) : Prop :=
  ∀ w ∈ words, readLE heap (r 2 - w.1) 8 = w.2

/-- They survive a step that keeps their bytes. -/
theorem Slots.copied {words : List (Word × Word)} (h : Slots r words mid)
    (same : ∀ w ∈ words, Copy mid heap (r 2 - w.1) (r 2 - w.1) 8) : Slots r words heap :=
  fun w mem => (read_copied (same w mem)).trans (h w mem)

/-- Both survive a step that changes other places and requests the blocks `new`. -/
theorem EarlyOpen.moved {words : List (Word × Word)}
    (now : EarlyOpen site lib cell x spent F' G mid) (slots : Slots r words mid)
    (step : Since H [] T k mid heap) (same : Frozen p mid heap) (parts : ∀ q ∈ T, Early r G q)
    (blocks : ∀ g ∈ new, Unused H mid g ∧ H.Owned heap g.1 g.2)
    (inside : ∀ w ∈ words, Part (r 2 - w.1, 8) (connectStack r))
    (away : ∀ q ∈ T, (∀ w ∈ words, Apart q (r 2 - w.1, 8)) ∨ ∃ g ∈ G, Part q g) :
    EarlyOpen site lib cell none (spent + k) F' (G ++ new) heap ∧ Slots r words heap :=
  ⟨now.build step same parts blocks, slots.copied fun w mem =>
    now.slot (z := (r 2 - w.1, 8)) step (inside w mem) fun q hit =>
      (away q hit).imp_left fun all => all w mem⟩

/-- Stores to such ranges are a step of the heap. -/
theorem EarlyOpen.since (now : EarlyOpen site lib cell x spent F' G mid)
    (stores : Changes T mid heap) (parts : ∀ q ∈ T, Early r G q) : Since H [] T 0 mid heap :=
  .changes stores fun q mem => by
    rcases parts q mem with ⟨part, -⟩ | ⟨g, hit, part⟩
    · exact taken_part (now.state.over.mine _ (.head _)) part
    · exact taken_part (now.state.mine g hit) part

/-- Both survive stores to other places. -/
theorem EarlyOpen.stored {words : List (Word × Word)}
    (now : EarlyOpen site lib cell x spent F' G mid) (slots : Slots r words mid)
    (stores : Changes T mid heap) (same : Frozen p mid heap) (parts : ∀ q ∈ T, Early r G q)
    (inside : ∀ w ∈ words, Part (r 2 - w.1, 8) (connectStack r))
    (away : ∀ q ∈ T, (∀ w ∈ words, Apart q (r 2 - w.1, 8)) ∨ ∃ g ∈ G, Part q g) :
    EarlyOpen site lib cell none spent F' G heap ∧ Slots r words heap := by
  have := now.moved slots (now.since stores parts) same parts (new := []) (by simp) inside away
  rwa [List.append_nil] at this

end BtcLean.Impl.ISA.RV64.Chain
