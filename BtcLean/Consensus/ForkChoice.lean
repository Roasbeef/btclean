import BtcLean.Consensus.Rule
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet
/-!
  # Fork choice

  Bitcoin Core v28.0 orders block index entries with
  `CBlockIndexWorkComparator` (`src/node/blockstorage.cpp:155-172`) and
  selects its tip in `FindMostWorkChain` (`src/validation.cpp:3240-3298`):
  among the candidate tips whose blocks are all present and none of whose
  ancestors failed validation, it takes the one with the most cumulative
  work, `nChainWork`. The comparator compares `nChainWork` first
  (`blockstorage.cpp:158-159`); only on equal work does it fall back to
  `nSequenceId`, the order in which the node received the blocks
  (`blockstorage.cpp:162-163`), and then to pointer order
  (`blockstorage.cpp:166-167`). Those two tie breaks depend on the node, not
  on the chain, so consensus fixes only the most-work part.

  `Preferred work valid candidates chain` is that part: the chain is a
  candidate, it is valid, and no valid candidate has more work. It is
  parametric in the type of chains, their work, and the validity predicate,
  so that it serves both header-chain validity
  (`HeaderChain/ForkChoice.lean`) and full block validity
  (`PreferredBlockChain`, `Consensus/ValidChain.lean`). Two
  preferred chains can differ: they then have equal work
  (`Preferred.work_eq`), and which one a node follows is the local tie
  break.

  `isPreferred` decides the predicate for a finite list of candidates, given
  validity as a checked `Rule`.

  `PreferredWithTieBreak work valid before candidates chain` refines
  `Preferred` with the comparator's fallback: the chain is preferred, and it
  comes `before` every other valid candidate of equal work. `before` is a
  parameter the node supplies; it stands for Core's order on equal-work
  entries, earlier `nSequenceId` first and then pointer order. What is
  transcribed is the shape of the comparator: work decides, and an order on
  the rest decides ties. What stays outside is how a node builds that order:
  the `nSequenceId` it assigns as block data arrives (zero for blocks loaded
  from disk), the pointer addresses, and `preciousblock`, which rewrites a
  sequence id. For an asymmetric order at most one chain is preferred with
  the tie break, and for a strict total order on a finite candidate set one
  exists.

  Not modelled, because they are node policy rather than consensus:
  `nMinimumChainWork` (`src/kernel/chainparams.cpp:118`), below which a node
  does not sync a header chain; `assumevalid`, which skips script checks
  below a configured block and never changes which chain is valid;
  checkpoints; and the `invalidateblock` and `preciousblock` commands
  (`validation.cpp:3601, 3632`), which change a node's candidates and tie
  breaks by operator request.

  Checked claims:

  * `Preferred.work_eq`: any two preferred chains have equal work.
  * `preferred_union_iff`: adding candidates none of which is a valid chain
    with more work than `chain` does not change whether `chain` is
    preferred.
  * `not_preferred_of_lt`: a chain is not preferred when a valid candidate
    has more work; this is the reorganization condition.
  * `exists_preferred`: a finite set of candidates with at least one valid
    chain has a preferred chain.
  * `isPreferred_iff`: the checking function decides `Preferred` over the
    candidates in a list.
  * `PreferredWithTieBreak.preferred`: a chain preferred with a tie break is
    preferred.
  * `PreferredWithTieBreak.unique`: for an asymmetric tie break, two chains
    preferred with it are the same chain.
  * `exists_preferredWithTieBreak`: for a strict total order as tie break, a
    finite set of candidates with a valid chain has a chain preferred with
    that tie break.
  * `preferred_iff_of_work_eq`, `preferredWithTieBreak_iff_of_work_eq`: two
    work functions that agree on every valid candidate give the same
    preferred chains, with or without a tie break. This is how Core's
    wrapped 256-bit `nChainWork` is related to the unbounded work.
-/

namespace BtcLean.Consensus

variable {α : Type*}

/-- `chain` is a candidate, it is valid, and no valid candidate has more
work than it. -/
def Preferred (work : α → Nat) (valid : α → Prop) (candidates : Set α) (chain : α) : Prop :=
  chain ∈ candidates ∧ valid chain ∧ ∀ other ∈ candidates, valid other → work other ≤ work chain

/-- Any two preferred chains have equal work. -/
theorem Preferred.work_eq {work : α → Nat} {valid : α → Prop} {candidates : Set α}
    {chain₁ chain₂ : α} (h₁ : Preferred work valid candidates chain₁)
    (h₂ : Preferred work valid candidates chain₂) : work chain₁ = work chain₂ :=
  le_antisymm (h₂.2.2 chain₁ h₁.1 h₁.2.1) (h₁.2.2 chain₂ h₂.1 h₂.2.1)

/-- If no valid chain among the added candidates has more work than a
candidate `chain`, `chain` is preferred among the enlarged set exactly when
it is preferred among the original set. -/
theorem preferred_union_iff {work : α → Nat} {valid : α → Prop} {candidates added : Set α}
    {chain : α} (hmem : chain ∈ candidates)
    (hadded : ∀ other ∈ added, valid other → work other ≤ work chain) :
    Preferred work valid (candidates ∪ added) chain ↔ Preferred work valid candidates chain := by
  constructor
  · rintro ⟨-, hvalid, hmax⟩
    exact ⟨hmem, hvalid, fun other hother => hmax other (Or.inl hother)⟩
  · rintro ⟨-, hvalid, hmax⟩
    refine ⟨Or.inl hmem, hvalid, fun other hother hv => ?_⟩
    rcases hother with hother | hother
    · exact hmax other hother hv
    · exact hadded other hother hv

/-- A chain is not preferred when some valid candidate has strictly more
work than it. -/
theorem not_preferred_of_lt {work : α → Nat} {valid : α → Prop} {candidates : Set α}
    {chain other : α} (hmem : other ∈ candidates) (hvalid : valid other)
    (hlt : work chain < work other) : ¬ Preferred work valid candidates chain := by
  rintro ⟨-, -, hmax⟩
  exact absurd (hmax other hmem hvalid) (not_le.mpr hlt)

/-- A finite set of candidates containing a valid chain has a preferred
chain. -/
theorem exists_preferred {work : α → Nat} {valid : α → Prop} {candidates : Set α}
    (hfinite : candidates.Finite) (hnonempty : ∃ chain ∈ candidates, valid chain) :
    ∃ chain, Preferred work valid candidates chain := by
  have hsep : {chain | chain ∈ candidates ∧ valid chain}.Finite :=
    hfinite.subset fun _ h => h.1
  obtain ⟨chain, hmem, hvalid⟩ := hnonempty
  obtain ⟨best, hbest, hmax⟩ := Finset.exists_max_image hsep.toFinset work
    ⟨chain, hsep.mem_toFinset.mpr ⟨hmem, hvalid⟩⟩
  obtain ⟨hbestMem, hbestValid⟩ := hsep.mem_toFinset.mp hbest
  exact ⟨best, hbestMem, hbestValid, fun other hother hv =>
    hmax other (hsep.mem_toFinset.mpr ⟨hother, hv⟩)⟩

/-! ## A node-local tie break -/

/-- `chain` is preferred, and it comes `before` every other valid candidate of
equal work: the most-work rule refined by a strict order the node supplies,
standing for `CBlockIndexWorkComparator`'s fallback to arrival order. -/
def PreferredWithTieBreak (work : α → Nat) (valid : α → Prop) (before : α → α → Prop)
    (candidates : Set α) (chain : α) : Prop :=
  Preferred work valid candidates chain ∧
    ∀ other ∈ candidates, valid other → work other = work chain → other ≠ chain →
      before chain other

/-- A chain preferred with a tie break is preferred: the tie break never
overrides work. -/
theorem PreferredWithTieBreak.preferred {work : α → Nat} {valid : α → Prop}
    {before : α → α → Prop} {candidates : Set α} {chain : α}
    (h : PreferredWithTieBreak work valid before candidates chain) :
    Preferred work valid candidates chain :=
  h.1

/-- For an asymmetric tie break, two chains preferred with that tie break are
the same chain. -/
theorem PreferredWithTieBreak.unique {work : α → Nat} {valid : α → Prop}
    {before : α → α → Prop} [Std.Asymm before] {candidates : Set α} {chain₁ chain₂ : α}
    (h₁ : PreferredWithTieBreak work valid before candidates chain₁)
    (h₂ : PreferredWithTieBreak work valid before candidates chain₂) : chain₁ = chain₂ := by
  by_contra hne
  have hwork := Preferred.work_eq h₁.1 h₂.1
  exact Std.Asymm.asymm _ _ (h₁.2 chain₂ h₂.1.1 h₂.1.2.1 hwork.symm (Ne.symm hne))
    (h₂.2 chain₁ h₁.1.1 h₁.1.2.1 hwork hne)

/-- For a strict total order as tie break, a finite set of candidates
containing a valid chain has a chain preferred with that tie break. -/
theorem exists_preferredWithTieBreak {work : α → Nat} {valid : α → Prop}
    {before : α → α → Prop} [IsStrictTotalOrder α before] {candidates : Set α}
    (hfinite : candidates.Finite) (hnonempty : ∃ chain ∈ candidates, valid chain) :
    ∃ chain, PreferredWithTieBreak work valid before candidates chain := by
  obtain ⟨best, hbest⟩ := exists_preferred (work := work) hfinite hnonempty
  have htied : {c | Preferred work valid candidates c}.Finite := hfinite.subset fun _ h => h.1
  obtain ⟨⟨chain, hchain⟩, -, hmin⟩ :=
    (Set.Finite.wellFoundedOn (r := before) htied).has_min Set.univ ⟨⟨best, hbest⟩, trivial⟩
  refine ⟨chain, hchain, fun other hother hv hwork hne => ?_⟩
  have hpref : Preferred work valid candidates other :=
    ⟨hother, hv, fun x hx hxv => hwork ▸ hchain.2.2 x hx hxv⟩
  have hnot : ¬ before other chain := hmin ⟨other, hpref⟩ trivial
  by_contra hlt
  exact hne (Std.Trichotomous.trichotomous chain other hlt hnot).symm

/-! ## Changing the work function -/

/-- If two work functions agree on every valid candidate, a chain is preferred
under the first exactly when it is preferred under the second. -/
theorem preferred_iff_of_work_eq {work work' : α → Nat} {valid : α → Prop}
    {candidates : Set α} {chain : α}
    (hwork : ∀ other ∈ candidates, valid other → work other = work' other) :
    Preferred work valid candidates chain ↔ Preferred work' valid candidates chain := by
  constructor
  · rintro ⟨hmem, hvalid, hmax⟩
    refine ⟨hmem, hvalid, fun other hother hv => ?_⟩
    rw [← hwork other hother hv, ← hwork chain hmem hvalid]
    exact hmax other hother hv
  · rintro ⟨hmem, hvalid, hmax⟩
    refine ⟨hmem, hvalid, fun other hother hv => ?_⟩
    rw [hwork other hother hv, hwork chain hmem hvalid]
    exact hmax other hother hv

/-- If two work functions agree on every valid candidate, a chain is preferred
with a tie break under the first exactly when it is preferred with the same
tie break under the second. -/
theorem preferredWithTieBreak_iff_of_work_eq {work work' : α → Nat} {valid : α → Prop}
    {before : α → α → Prop} {candidates : Set α} {chain : α}
    (hwork : ∀ other ∈ candidates, valid other → work other = work' other) :
    PreferredWithTieBreak work valid before candidates chain ↔
      PreferredWithTieBreak work' valid before candidates chain := by
  constructor
  · rintro ⟨hpref, htie⟩
    refine ⟨(preferred_iff_of_work_eq hwork).mp hpref, fun other hother hv heq hne => ?_⟩
    rw [← hwork other hother hv, ← hwork chain hpref.1 hpref.2.1] at heq
    exact htie other hother hv heq hne
  · rintro ⟨hpref, htie⟩
    refine ⟨(preferred_iff_of_work_eq hwork).mpr hpref, fun other hother hv heq hne => ?_⟩
    rw [hwork other hother hv, hwork chain hpref.1 hpref.2.1] at heq
    exact htie other hother hv heq hne

/-- Decide whether `chain` is preferred among the candidates in a list, with
validity given as a checked rule. -/
def isPreferred [DecidableEq α] (work : α → Nat) (valid : Rule α) (candidates : List α)
    (chain : α) : Bool :=
  decide (chain ∈ candidates) && valid.check chain &&
    candidates.all fun other => !valid.check other || decide (work other ≤ work chain)

/-- The checking function accepts exactly the chains preferred among the
candidates in the list. -/
theorem isPreferred_iff [DecidableEq α] (work : α → Nat) (valid : Rule α)
    (candidates : List α) (chain : α) :
    isPreferred work valid candidates chain = true ↔
      Preferred work valid.Holds {other | other ∈ candidates} chain := by
  simp only [isPreferred, Bool.and_eq_true, decide_eq_true_eq, valid.check_iff, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Preferred, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun other _ => ?_
  have := valid.check_iff other
  cases h : valid.check other <;> simp_all

end BtcLean.Consensus
