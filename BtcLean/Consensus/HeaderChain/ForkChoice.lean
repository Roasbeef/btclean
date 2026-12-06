import BtcLean.Consensus.ForkChoice
import BtcLean.Consensus.HeaderChain.Valid
/-!
  # Fork choice over header chains

  `HeaderChainParams.PreferredHeaderChain` instantiates `Preferred` with
  chains as tip-first header lists, work as `chainWork` (the unbounded sum of
  Core's `GetBlockProof` over the headers, genesis included, which is what
  `nChainWork` accumulates), and validity as `ValidHeaderChain`.

  This is fork choice over header validity only. Core's `FindMostWorkChain`
  also skips a candidate whose blocks are missing or any of whose ancestors
  failed full block validation. `PreferredBlockChain`
  (`Consensus/ValidChain.lean`) is fork choice over full block validity:
  `ValidChain` takes the place of `ValidHeaderChain` in `Preferred`, and the
  generic theorems of `Consensus/ForkChoice.lean` carry over unchanged.

  Core compares the wrapped 256-bit `nChainWork`. Below `2 ^ 256` the wrapped
  and unbounded values are equal (`coreChainWork_eq_chainWork_of_lt`), so the
  two orders agree on chains whose work is below `2 ^ 256`
  (`coreChainWork_lt_iff`); `Valid.lean` says why that bound is a hypothesis.

  Checked claims:

  * `HeaderChainParams.preferredHeaderChain_extend`: a valid header on top of
    a preferred chain gives a chain with strictly more work; among the
    candidates with that extension added, the old chain is no longer
    preferred and the extension is.
  * `HeaderChainParams.PreferredHeaderChain.chainWork_eq`: two preferred
    header chains have equal work.
  * `HeaderChainParams.preferredHeaderChain_union_iff`: adding candidates
    with no valid chain of more work does not change whether a chain is
    preferred.
  * `HeaderChainParams.not_preferredHeaderChain_of_lt`: if a valid candidate
    has more work than the current chain, the current chain is not
    preferred.
  * `HeaderChainParams.exists_preferredHeaderChain`: a finite set of
    candidates containing a valid header chain has a preferred one.
  * `HeaderChainParams.isPreferredHeaderChain_iff`: the checking function
    decides header-chain preference among the candidates in a list.
  * `coreChainWork_lt_iff`: below `2 ^ 256`, comparing Core's wrapped work is
    comparing chain work.
  * `HeaderChainParams.preferredHeaderChain_iff_coreChainWork`,
    `HeaderChainParams.preferredWithTieBreak_iff_coreChainWork`: when every
    valid candidate has work below `2 ^ 256`, header-chain preference with
    Core's wrapped work is preference with the unbounded work, with or
    without a tie break.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- Below `2 ^ 256`, Core's wrapped work of one header list is less than
another's exactly when its chain work is less. -/
theorem coreChainWork_lt_iff {headers₁ headers₂ : List BlockHeader}
    (h₁ : chainWork headers₁ < 2 ^ 256) (h₂ : chainWork headers₂ < 2 ^ 256) :
    coreChainWork headers₁ < coreChainWork headers₂ ↔ chainWork headers₁ < chainWork headers₂ := by
  rw [coreChainWork_eq_chainWork_of_lt h₁, coreChainWork_eq_chainWork_of_lt h₂]

namespace HeaderChainParams

/-- `chain` is a candidate, it is a valid header chain, and no valid header
chain among the candidates has more work. -/
def PreferredHeaderChain (P : HeaderChainParams) (candidates : Set (List BlockHeader))
    (chain : List BlockHeader) : Prop :=
  Preferred chainWork (ValidHeaderChain P) candidates chain

variable {P : HeaderChainParams}

/-- Putting a header on a preferred chain to form a valid chain gives a chain
with strictly more work; once the extension is a candidate, the old chain is
not preferred and the extension is. -/
theorem preferredHeaderChain_extend {candidates : Set (List BlockHeader)}
    {chain : List BlockHeader} {header : BlockHeader}
    (hpreferred : P.PreferredHeaderChain candidates chain)
    (hvalid : ValidHeaderChain P (header :: chain)) :
    chainWork chain < chainWork (header :: chain) ∧
      ¬ P.PreferredHeaderChain (insert (header :: chain) candidates) chain ∧
      P.PreferredHeaderChain (insert (header :: chain) candidates) (header :: chain) := by
  obtain ⟨parent, rest, rfl⟩ := List.exists_cons_of_ne_nil hpreferred.2.1.ne_nil
  have hlt := hvalid.chainWork_lt_cons
  refine ⟨hlt, not_preferred_of_lt (Set.mem_insert _ _) hvalid hlt,
    Set.mem_insert _ _, hvalid, fun other hother hv => ?_⟩
  rcases hother with rfl | hother
  · exact le_rfl
  · exact le_trans (hpreferred.2.2 other hother hv) hlt.le

/-- Two preferred header chains have equal work. -/
theorem PreferredHeaderChain.chainWork_eq {candidates : Set (List BlockHeader)}
    {chain₁ chain₂ : List BlockHeader} (h₁ : P.PreferredHeaderChain candidates chain₁)
    (h₂ : P.PreferredHeaderChain candidates chain₂) : chainWork chain₁ = chainWork chain₂ :=
  Preferred.work_eq h₁ h₂

/-- If no valid header chain among the added candidates has more work than a
candidate `chain`, `chain` is preferred among the enlarged set exactly when
it is preferred among the original set. -/
theorem preferredHeaderChain_union_iff {candidates added : Set (List BlockHeader)}
    {chain : List BlockHeader} (hmem : chain ∈ candidates)
    (hadded : ∀ other ∈ added, ValidHeaderChain P other → chainWork other ≤ chainWork chain) :
    P.PreferredHeaderChain (candidates ∪ added) chain ↔ P.PreferredHeaderChain candidates chain :=
  preferred_union_iff hmem hadded

/-- If a valid header chain among the candidates has more work than the
current chain, the current chain is not preferred: a node following it
reorganizes. -/
theorem not_preferredHeaderChain_of_lt {candidates : Set (List BlockHeader)}
    {current other : List BlockHeader} (hmem : other ∈ candidates)
    (hvalid : ValidHeaderChain P other) (hlt : chainWork current < chainWork other) :
    ¬ P.PreferredHeaderChain candidates current :=
  not_preferred_of_lt hmem hvalid hlt

/-- A finite set of candidates containing a valid header chain has a
preferred header chain. -/
theorem exists_preferredHeaderChain {candidates : Set (List BlockHeader)}
    (hfinite : candidates.Finite) (hnonempty : ∃ chain ∈ candidates, ValidHeaderChain P chain) :
    ∃ chain, P.PreferredHeaderChain candidates chain :=
  exists_preferred hfinite hnonempty

/-- Decide whether `chain` is a preferred header chain among the candidates
in a list. -/
def isPreferredHeaderChain (P : HeaderChainParams) (candidates : List (List BlockHeader))
    (chain : List BlockHeader) : Bool :=
  isPreferred chainWork P.validHeaderChainRule candidates chain

/-- The checking function accepts exactly the preferred header chains among
the candidates in the list. -/
theorem isPreferredHeaderChain_iff (candidates : List (List BlockHeader))
    (chain : List BlockHeader) :
    P.isPreferredHeaderChain candidates chain = true ↔
      P.PreferredHeaderChain {other | other ∈ candidates} chain :=
  isPreferred_iff chainWork P.validHeaderChainRule candidates chain

/-- If every valid candidate has chain work below `2 ^ 256`, a chain is a
preferred header chain exactly when it is preferred with Core's wrapped
`nChainWork` as the work. -/
theorem preferredHeaderChain_iff_coreChainWork {candidates : Set (List BlockHeader)}
    {chain : List BlockHeader}
    (hwork : ∀ other ∈ candidates, ValidHeaderChain P other → chainWork other < 2 ^ 256) :
    P.PreferredHeaderChain candidates chain ↔
      Preferred coreChainWork (ValidHeaderChain P) candidates chain :=
  preferred_iff_of_work_eq fun other hother hv =>
    (coreChainWork_eq_chainWork_of_lt (hwork other hother hv)).symm

/-- If every valid candidate has chain work below `2 ^ 256`, a chain is
preferred among header chains with a tie break exactly when it is preferred
with the same tie break and Core's wrapped `nChainWork` as the work. -/
theorem preferredWithTieBreak_iff_coreChainWork {candidates : Set (List BlockHeader)}
    {chain : List BlockHeader} {before : List BlockHeader → List BlockHeader → Prop}
    (hwork : ∀ other ∈ candidates, ValidHeaderChain P other → chainWork other < 2 ^ 256) :
    PreferredWithTieBreak chainWork (ValidHeaderChain P) before candidates chain ↔
      PreferredWithTieBreak coreChainWork (ValidHeaderChain P) before candidates chain :=
  preferredWithTieBreak_iff_of_work_eq fun other hother hv =>
    (coreChainWork_eq_chainWork_of_lt (hwork other hother hv)).symm

end HeaderChainParams

end BtcLean.Consensus
