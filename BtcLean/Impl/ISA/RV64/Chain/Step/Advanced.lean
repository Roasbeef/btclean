import BtcLean.Impl.ISA.RV64.Chain.Active.BranchPath
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Choice
import BtcLean.Impl.ISA.RV64.Chain.Step.Alike

/-!
  # The way of the active chain to the best candidate

  A step of the chain activation connects blocks of one branch. It stops when the active chain has
  more work than before, at the end of the branch, or at a block that does not connect.

  Checked claims:
  * `Advanced.start`: the active chain is the common part of the old chain and the branch.
  * `Advanced.next`: one more block connects, and the program removes worse candidates.
  * `Advanced.stop`: the next block does not connect.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The active chain has the first `c` entries of the branch `bs`. The first `a` entries were in
the active chain of the state `V`. The others have connected one after the other. If there is an
entry `bad`, it is the next one, and it has failed. -/
structure Advanced (K : ChainPlace) (bs : Branch) (fits : List Word → Word → Prop)
    (V : ChainView) (a c : Nat) (bad : Option Word) (V' : ChainView) : Prop where
  /-- The active chain. -/
  active : V'.active = bs.path.take c
  /-- It has the common part. -/
  low : a ≤ c
  /-- It is a part of the branch. -/
  high : c ≤ bs.length
  /-- The new blocks connect. -/
  fitted : ∀ k e, a ≤ k → k < c → bs.path[k]? = some e → fits (bs.path.take k) e
  /-- The other blocks have the same flags as before. -/
  flags : ∀ e ∈ K.known, some e ≠ bad → V'.status e &&& 104#64 = V.status e &&& 104#64
  /-- The candidates that remain do not come before the new tip. -/
  tips : ∀ x, x ∈ V'.candidates ↔ x ∈ V.candidates ∧ some x ≠ bad ∧
    (a < c → ∀ t, bs.path[c - 1]? = some t → ¬K.tree.ranks.Less x t)
  /-- The failed block. -/
  failed : ∀ e, bad = some e →
    bs.path[c]? = some e ∧ ¬fits (bs.path.take c) e ∧ V'.status e &&& 32#64 ≠ 0#64

variable {K : ChainPlace} {bs : Branch} {fits : List Word → Word → Prop} {V W X : ChainView}
  {a c : Nat} {e : Word} {T : Shape} {xs : List Word}

/-- Two states with the same list of candidates have the same set of candidates. -/
theorem Alike.candidates (h : Alike K V W) : W.candidates = V.candidates := by
  unfold ChainView.candidates
  rw [h.tips]

/-- The active chain is the common part. -/
theorem Advanced.start (active : W.active = bs.path.take a) (high : a ≤ bs.length)
    (alike : Alike K V W) : Advanced K bs fits V a a none W where
  active := active
  low := Nat.le_refl a
  high := high
  fitted _ _ low high _ := absurd high (Nat.not_lt.mpr low)
  flags e mem _ := alike.flags e mem
  tips x := by simp [alike.candidates]
  failed _ eq := nomatch eq

/-- A function has kept the active chain, the candidates and the flags. -/
theorem Advanced.calm {bad : Option Word} (h : Advanced K bs fits V a c bad W)
    (active : X.active = W.active) (alike : Alike K W X)
    (known : ∀ e, bad = some e → e ∈ K.known) : Advanced K bs fits V a c bad X where
  active := active.trans h.active
  low := h.low
  high := h.high
  fitted := h.fitted
  flags e mem ne := (alike.flags e mem).trans (h.flags e mem ne)
  tips x := by rw [alike.candidates, h.tips]
  failed e eq := by
    obtain ⟨at_, no, flag⟩ := h.failed e eq
    have same := alike.flags e (known e eq)
    refine ⟨at_, no, fun zero => flag ?_⟩
    generalize X.status e = x at same zero
    generalize W.status e = w at same ⊢
    bv_decide

/-- The next block connects, and the program removes the candidates before it. -/
theorem Advanced.next (h : Advanced K bs fits V a c none W) (at_ : bs.path[c]? = some e)
    (fit : fits W.active e) (active : X.active = W.active ++ [e]) (alike : Alike K W X)
    (split : X.tips.list = xs ++ T.list) (less : ∀ x ∈ xs, K.tree.ranks.Less (X.key x) e)
    (rest : ∀ x ∈ T.list, ¬K.tree.ranks.Less (X.key x) e)
    (climbs : 0 < c → ∀ t, bs.path[c - 1]? = some t → K.tree.ranks.Less t e) :
    Advanced K bs fits V a (c + 1) none { X with tips := T } where
  active := by
    rw [List.take_add_one, at_, ← h.active]
    exact active
  low := Nat.le_succ_of_le h.low
  high := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rwa [path_length] at this
  fitted k x low high one := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ high) with less | rfl
    · exact h.fitted k x low less one
    · obtain rfl := Option.some.inj (at_.symm.trans one)
      rwa [← h.active]
  flags x mem ne := (alike.flags x mem).trans (h.flags x mem ne)
  tips x := by
    have old : x ∈ W.candidates ↔ x ∈ X.candidates := by rw [alike.candidates]
    have new : x ∈ ChainView.candidates { X with tips := T } ↔
        x ∈ X.candidates ∧ ¬K.tree.ranks.Less x e := by
      simp only [ChainView.candidates, Set.mem_ofPred_eq, List.mem_map, split, List.mem_append]
      constructor
      · rintro ⟨y, mem, rfl⟩
        exact ⟨⟨y, .inr mem, rfl⟩, rest y mem⟩
      · rintro ⟨⟨y, mem | mem, rfl⟩, no⟩
        · exact absurd (less y mem) no
        · exact ⟨y, mem, rfl⟩
    rw [new, ← old, h.tips, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun both _ t one => ?_, fun all =>
      ⟨fun more t one under => ?_, all (Nat.lt_succ_of_le h.low) e at_⟩⟩
    · obtain rfl := Option.some.inj (at_.symm.trans one)
      exact both.2
    · exact all (Nat.lt_succ_of_le h.low) e at_ (Ranks.less_trans under
        (climbs (Nat.zero_lt_of_lt more) t one))
  failed _ eq := nomatch eq

/-- The next block does not connect. -/
theorem Advanced.stop (h : Advanced K bs fits V a c none W) (at_ : bs.path[c]? = some e)
    (no : ¬fits W.active e) (active : X.active = W.active)
    (tips : X.tips.list.map X.key = (W.tips.list.map W.key).filter (· ≠ e))
    (flags : ∀ x ∈ K.known, x ≠ e → X.status x &&& 104#64 = W.status x &&& 104#64)
    (flag : X.status e &&& 32#64 ≠ 0#64) : Advanced K bs fits V a c (some e) X where
  active := active.trans h.active
  low := h.low
  high := h.high
  fitted := h.fitted
  flags x mem ne := (flags x mem fun same => ne (congrArg some same)).trans
    (h.flags x mem (by simp))
  tips x := by
    have : x ∈ X.candidates ↔ x ∈ W.candidates ∧ x ≠ e := by
      simp only [ChainView.candidates, Set.mem_ofPred_eq]
      rw [tips, List.mem_filter, decide_eq_true_eq]
    rw [this, h.tips, and_assoc, and_assoc]
    refine and_congr_right fun _ => ?_
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq]
    exact and_comm
  failed x eq := by
    obtain rfl := Option.some.inj eq
    exact ⟨at_, h.active ▸ no, flag⟩

end BtcLean.Impl.ISA.RV64.Chain
