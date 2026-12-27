import BtcLean.Consensus.ForkChoice
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Narrowed

/-!
  # The choice of the best chain

  The program looks at the greatest candidate and removes candidates that the node cannot
  follow. This file proves that the last remaining candidate is the one that the consensus rule
  prefers.

  Checked claims:
  * `Selected.chosen`: the result has the most work of all candidates that the node can follow.
    The arrival number and the address decide between candidates with the same work.
  * `Chosen.unique`: there is only one such result.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (PreferredWithTieBreak)
open BtcLean.Impl.Btcd.RiscV (Word)

variable {K : ChainPlace} {V W : ChainView} {x y : Word}

/-- The program has chosen the last candidate of `W`, or there is no candidate left. -/
def Selected (K : ChainPlace) (V W : ChainView) (x : Word) : Prop :=
  x = 0#64 ∧ W.tips.list = [] ∨
    Usable K.tree V.active V.status x ∧ ∃ n, W.tips.list.getLast? = some n ∧ V.key n = x

/-- The candidates in the set. -/
def ChainView.candidates (V : ChainView) : Set Word := {e | e ∈ V.tips.list.map V.key}

/-- The entry `x` is the best candidate that the node can follow by work, arrival and address. It
is zero if the node cannot follow any candidate. -/
def Chosen (K : ChainPlace) (V : ChainView) (x : Word) : Prop :=
  x = 0#64 ∧ (∀ e ∈ V.candidates, ¬Usable K.tree V.active V.status e) ∨
    PreferredWithTieBreak K.tree.ranks.work (Usable K.tree V.active V.status)
      (fun a b => K.tree.ranks.Less b a) V.candidates x

/-- The last remaining candidate is the best one that the node can follow. -/
theorem Selected.chosen (h : Selected K V W x) (narrowed : Narrowed K V W)
    (sorted : W.tips.list.Pairwise fun a b => K.tree.ranks.Less (W.key a) (W.key b)) :
    Chosen K V x := by
  have still (e : Word) (mem : e ∈ V.candidates) (good : Usable K.tree V.active V.status e) :
      ∃ n ∈ W.tips.list, V.key n = e := by
    obtain ⟨n, inside, rfl⟩ := List.mem_map.mp mem
    exact ⟨n, (narrowed.lost n inside).resolve_right (not_not_intro good), rfl⟩
  rcases h with ⟨rfl, none⟩ | ⟨good, n, last, rfl⟩
  · refine .inl ⟨rfl, fun e mem good => ?_⟩
    obtain ⟨n, inside, _⟩ := still e mem good
    simp [none] at inside
  obtain ⟨xs, order⟩ := List.getLast?_eq_some_iff.mp last
  rw [narrowed.key, order] at sorted
  have less (e : Word) (mem : e ∈ V.candidates) (good : Usable K.tree V.active V.status e)
      (ne : e ≠ V.key n) : K.tree.ranks.Less e (V.key n) := by
    obtain ⟨a, inside, rfl⟩ := still e mem good
    rw [order, List.mem_append, List.mem_singleton] at inside
    rcases inside with inside | rfl
    · exact (List.pairwise_append.mp sorted).2.2 a inside n (.head _)
    · exact absurd rfl ne
  refine .inr ⟨⟨?_, good, fun e mem usable => ?_⟩, fun e mem usable _ ne => less e mem usable ne⟩
  · exact List.mem_map_of_mem (narrowed.fewer.mem (by simp [order]))
  · by_cases same : e = V.key n
    · rw [same]
    · exact Ranks.less_work (less e mem usable same)

/-- There is only one best candidate. -/
theorem Chosen.unique (h : Chosen K V x) (k : Chosen K V y) : x = y := by
  have : Std.Asymm fun a b => K.tree.ranks.Less b a := ⟨fun _ _ => Ranks.less_asymm⟩
  rcases h with ⟨rfl, none⟩ | h <;> rcases k with ⟨rfl, none'⟩ | k
  · rfl
  · exact absurd k.1.2.1 (none _ k.1.1)
  · exact absurd h.1.2.1 (none' _ h.1.1)
  · exact h.unique k

end BtcLean.Impl.ISA.RV64.Chain
