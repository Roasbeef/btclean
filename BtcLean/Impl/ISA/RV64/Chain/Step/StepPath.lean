import BtcLean.Impl.ISA.RV64.Chain.MostWork.Choice
import BtcLean.Impl.ISA.RV64.Chain.Step.ForkPath
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPlace

/-!
  # The branch that a step of Core's chain activation connects

  Checked claims:
  * `path_entry`: what the program finds in an entry of the branch.
  * `path_back`: an entry leads to the entry before it.
  * `StepPath.rises`: the last entry does not come before another entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The branch `bs` leads to the best candidate. It has the first `a` entries in common with the
active chain of the state `V`. The node has the blocks of the other entries, and it does not know
that one of them failed. -/
structure StepPath (p : Permissions) (K : ChainPlace) (A : StepPlace) (m : Memory)
    (V : ChainView) (bs : Branch) (a : Nat) : Prop where
  /-- The branch is in memory. -/
  branch : BranchAt p bs m
  /-- Its last entry is the best candidate. -/
  tip : A.most = bs.tip
  /-- It is a candidate. -/
  top : A.most ∈ V.candidates
  /-- The entries are known. -/
  known : ∀ e ∈ bs.path, e ∈ K.known
  /-- The best candidate is not too high. If all its blocks are new, the list of connected blocks
  still fits a block of the allocator, also after the list has doubled its size. -/
  few : 48 * (bs.length + 1) ≤ largeLimit
  /-- The common part. -/
  common : Common V.active bs a
  /-- The other entries are sound. -/
  sound : ∀ j e, a ≤ j → bs.path[j]? = some e → Sound V.status e
  /-- Each entry has more work than the one before. -/
  climbs : ∀ j d e, bs.path[j]? = some d → bs.path[j + 1]? = some e →
    K.tree.ranks.work d < K.tree.ranks.work e

variable {p : Permissions} {K : ChainPlace} {A : StepPlace} {m heap : Memory} {V : ChainView}
  {bs : Branch} {a i j : Nat} {d e : Word}

/-- The heights of the entries do not overflow. -/
theorem StepPath.short (h : StepPath p K A m V bs a) : bs.length + 32 ≤ 2 ^ 31 := by
  have few := h.few
  unfold largeLimit at few
  omega

/-- The pointers and the height of an entry do not change, and the program finds the height. -/
theorem path_entry (branch : BranchAt p bs m) (at_ : bs.path[i]? = some e) :
    Given p 8 (e, 28) ∧ readLE m (e + 24#64) 4 = BitVec.ofNat 64 i ∧ i < 2 ^ 31 := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [path_length] at lt
  rw [path_at lt] at at_
  obtain rfl := Option.some.inj at_
  have part := branch.below i
  have size := length_below lt
  obtain ⟨f, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  rw [cut] at part
  refine ⟨cut ▸ part.1.links, path_height branch lt, ?_⟩
  have := part.1.small
  rw [cut, List.length_cons] at size
  omega

/-- An entry of a branch leads to the entry before it. -/
theorem path_back (branch : BranchAt p bs m) (one : bs.path[i]? = some d)
    (two : bs.path[i + 1]? = some e) : readLE m (e + 8#64) 8 = d := by
  have lt := (List.getElem?_eq_some_iff.mp two).1
  rw [path_length] at lt
  rw [path_at (by omega)] at one
  rw [path_at lt] at two
  obtain rfl := Option.some.inj one
  obtain rfl := Option.some.inj two
  have at_ := branch.below (i + 1)
  have size := length_below lt
  obtain ⟨f, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  have lower : bs.below i = rest := by
    rw [← below_below (Nat.le_succ i) lt, cut, below_cons (by
      rw [cut, List.length_cons] at size
      omega)]
    have top := below_top (es := rest)
    rwa [show rest.length - 1 = i by rw [cut, List.length_cons] at size; omega] at top
  rw [cut] at at_ ⊢
  rw [lower]
  exact at_.1.previous

/-- The branch has an entry at each height. -/
theorem path_get (lt : i < bs.length) : ∃ e, bs.path[i]? = some e := ⟨_, path_at lt⟩

/-- The last entry of the branch. -/
theorem StepPath.last (h : StepPath p K A m V bs a) :
    0 < bs.length ∧ bs.path[bs.length - 1]? = some A.most := by
  have pos : 0 < bs.length := Nat.lt_of_lt_of_le h.common.some h.common.right
  exact ⟨pos, by rw [path_at (by omega), below_top, h.tip]⟩

/-- The work grows along the branch. -/
theorem StepPath.grows (h : StepPath p K A m V bs a) (one : bs.path[i]? = some d)
    (two : bs.path[j]? = some e) (lt : i < j) :
    K.tree.ranks.work d < K.tree.ranks.work e := by
  induction j generalizing e with
  | zero => omega
  | succ j ih =>
    have size := (List.getElem?_eq_some_iff.mp two).1
    obtain ⟨c, at_⟩ := path_get (bs := bs) (i := j) (by rw [path_length] at size; omega)
    have last := h.climbs j c e at_ two
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | rfl
    · exact Nat.lt_trans (ih at_ less) last
    · rwa [Option.some.inj (one.symm.trans at_)]

/-- The best candidate does not come before an entry of the branch. -/
theorem StepPath.rises (h : StepPath p K A m V bs a) (one : bs.path[i]? = some d) :
    ¬K.tree.ranks.Less A.most d := by
  obtain ⟨pos, last⟩ := h.last
  have size := (List.getElem?_eq_some_iff.mp one).1
  rw [path_length] at size
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt size) with less | rfl
  · have := h.grows one last less
    exact fun under => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Ranks.less_work under) this)
  · rw [Option.some.inj (one.symm.trans last)]
    exact Ranks.less_irrefl

end BtcLean.Impl.ISA.RV64.Chain
