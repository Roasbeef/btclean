import BtcLean.Impl.ISA.RV64.Chain.Coins.Moving
import BtcLean.Impl.ISA.RV64.Chain.SinceGone

/-!
# The function returns blocks that it got on its way

Checked claims:

* `HandingOver.release`: after the blocks have been returned, the view is as before and the function
  has no blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {V : CoinView p H}
  {S F F' G gone T : List (Word × Nat)} {coins : UtxoSet}
  {m heap out : Memory} {spent c : Nat}

/-- The function returns some of its blocks and changes some of the ranges `S`. -/
theorem HandingOver.release (h : HandingOver V S v coins F m spent F' G heap)
    (step : Since H gone T c heap out) (same : Frozen p heap out) (old : ∀ g ∈ gone, g ∈ G)
    (sizes : ∀ g ∈ gone, 0 < g.2) (parts : ∀ q ∈ T, ∃ s ∈ S, Part q s) :
    HandingOver V S v coins F m (spent + c) F' [] out := by
  have clear : ∀ q ∈ gone ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.gap q (old q mem) f inside).symm
    · obtain ⟨s, from_, part⟩ := parts q mem
      exact ((h.away s from_ f (List.mem_append_left _ inside)).mono_right part).symm
  have view := V.after h.view step same sizes clear
  have room := V.room_after h.view step same sizes clear
  have grown : Spread H m F F' := fun x own gap => outside_iff.mpr fun f mem =>
    outside_iff.mp (h.grown x own gap) f (List.mem_append_left _ mem)
  have outside {x : Word} (own : H.taken m x) (gap : Outside F x) : Outside gone x :=
    outside_iff.mpr fun g mem => outside_iff.mp (h.grown x own gap) g
      (List.mem_append_right _ (old g mem))
  refine ⟨h.taken, h.off, ?_, h.same.trans same, by rwa [List.append_nil], view, by simp⟩
  refine ⟨fun x own gap => ?_, fun x own gap => ?_, fun a k some nonzero live gap => ?_,
    fun k all => ?_⟩
  · have inner : Outside F x := outside_iff.mpr fun f mem =>
      outside_iff.mp gap f (List.mem_append_left _ mem)
    have ranges : Outside (gone ++ T) x := outside_iff.mpr fun q mem hit => by
      rcases List.mem_append.mp mem with mem | mem
      · exact outside_iff.mp (outside own inner) q mem hit
      · obtain ⟨s, from_, part⟩ := parts q mem
        exact outside_iff.mp gap s (List.mem_append_right _ from_) (part x hit)
    have one := step.keeps x (h.step.used x own inner) ranges
    exact ⟨one.1.trans (h.step.keeps x own gap).1, one.2⟩
  · exact step.used x (h.step.used x own gap) (outside own gap)
  · refine step.blocks a k some nonzero (h.step.blocks a k some nonzero live gap) fun g mem eq => ?_
    have own : H.taken m a := by
      have := Heap.block_owned live 0 some
      rwa [BitVec.add_zero] at this
    refine outside_iff.mp (outside own gap) g mem ?_
    rw [eq, Hits, BitVec.sub_self]
    exact sizes g mem
  · exact room k (h.step.room (k + c) (by rwa [Nat.add_assoc, Nat.add_comm c]))

end BtcLean.Impl.ISA.RV64.Chain
