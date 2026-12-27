import BtcLean.Impl.ISA.RV64.Chain.Step.StepPath

/-!
  # The old chain and the best candidate for a step of Core's chain activation on RV64

  Checked claims:
  * `StepChains.path`: the branch of the best candidate has a common part with the active chain, and
    the program can connect the entries above it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The active chain of the state `V` is the branch `as`. The branch `bs` leads to the best
candidate. The node knows the entries of both, and they have the same first block. -/
structure StepChains (p : Permissions) (K : ChainPlace) (A : StepPlace) (m : Memory)
    (V : ChainView) (as bs : Branch) : Prop where
  /-- The branch of the active chain is in memory. -/
  old : BranchAt p as m
  /-- It has an entry. -/
  real : as ≠ []
  /-- It is the active chain. -/
  active : V.active = as.path
  /-- Its entries are known. -/
  past : ∀ e ∈ as.path, e ∈ K.known
  /-- The other branch is in memory. -/
  new : BranchAt p bs m
  /-- It has an entry. -/
  real' : bs ≠ []
  /-- Its last entry is the best candidate. -/
  tip : A.most = bs.tip
  /-- This is a candidate. -/
  top : A.most ∈ V.candidates
  /-- The entries are known. -/
  known : ∀ e ∈ bs.path, e ∈ K.known
  /-- The best candidate is not too high. If all its blocks are new, the list of connected blocks
  still fits a block of the allocator, also after the list has doubled its size. -/
  few : 48 * (bs.length + 1) ≤ largeLimit
  /-- The first block is the same. -/
  first : (bs.below 0).tip = (as.below 0).tip
  /-- The entries outside the active chain are sound. -/
  sound : ∀ (j : Nat) (e : Word), bs.path[j]? = some e → V.active[j]? ≠ some e → Sound V.status e
  /-- Each entry has more work than the one before. -/
  climbs : ∀ j d e, bs.path[j]? = some d → bs.path[j + 1]? = some e →
    K.tree.ranks.work d < K.tree.ranks.work e

variable {p : Permissions} {K : ChainPlace} {A : StepPlace} {m : Memory} {V : ChainView}
  {as bs : Branch} {f : Word}

/-- The heights of the entries do not overflow. -/
theorem StepChains.short (h : StepChains p K A m V as bs) : bs.length + 32 ≤ 2 ^ 31 := by
  have few := h.few
  unfold largeLimit at few
  omega

/-- The active chain has a last entry, and it is known. -/
theorem StepChains.last (h : StepChains p K A m V as bs) :
    ∃ t ∈ K.known, V.active.getLast? = Option.some t := by
  have pos : V.active ≠ [] := by
    rw [h.active]
    intro none
    have := congrArg List.length none
    rw [path_length, List.length_nil] at this
    exact h.real (List.length_eq_zero_iff.mp this)
  exact ⟨_, h.past _ (h.active ▸ List.getLast_mem pos), List.getLast?_eq_some_getLast pos⟩

/-- `FindFork` returns the last common entry `f` of the two chains. -/
theorem StepChains.path (h : StepChains p K A m V as bs) (fork : ForkOf bs V.active f) :
    ∃ a, StepPath p K A m V bs a ∧ bs.path[a - 1]? = Option.some f ∧
      V.active[a - 1]? = Option.some f := by
  rw [h.active] at fork ⊢
  obtain ⟨a, common, rfl⟩ := fork.common h.new h.old h.real' h.real h.first
  have low := common.some
  have high := common.right
  have at_ : bs.path[a - 1]? = Option.some (bs.below (a - 1)).tip := path_at (by omega)
  refine ⟨a, ⟨h.new, h.tip, h.top, h.known, h.few, h.active ▸ common, fun j e le one => ?_,
    h.climbs⟩, at_, ?_⟩
  · have less := (List.getElem?_eq_some_iff.mp one).1
    rw [path_length] at less
    exact h.sound j e one fun same => common.above j le less (by rw [← h.active, same, one])
  · have := congrArg (·[a - 1]?) common.same
    simp only [List.getElem?_take] at this
    rwa [ite_eq_left (by omega), ite_eq_left (by omega), at_] at this

end BtcLean.Impl.ISA.RV64.Chain
