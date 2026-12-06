import BtcLean.Consensus.ValidChain
import BtcLean.Consensus.HeaderChain.WorkBound
/-!
  # Block-chain fork choice under Core's 256-bit work

  `PreferredBlockChain` compares the unbounded work of block chains. Core
  compares `nChainWork`, accumulated in a 256-bit number, so the value it
  compares is the work modulo `2 ^ 256`. `coreBlockChainWork` is that value
  for a block chain: Core's wrapped accumulation over the chain's headers.

  The general statement takes the honest hypothesis: when every valid
  candidate has work below `2 ^ 256`, preference under the unbounded work
  and preference under Core's wrapped work pick the same chains, with or
  without a node-supplied tie break. No length bound is needed.

  On mainnet the hypothesis follows from the length alone. A valid block
  chain's headers form a valid header chain of the same length
  (`ValidChain.validHeaderChain`), and every valid mainnet header chain of at
  most 216,063 headers has work below `2 ^ 256`
  (`ValidHeaderChain.mainnet_chainWork_lt_of_length_le`). So among
  candidates of at most 216,063 blocks each, Core's comparison and the
  unbounded comparison agree.

  Checked claims:

  * `blockChainHeaders_length`: a block chain has as many headers as
    blocks.
  * `coreBlockChainWork_eq_of_lt`: below `2 ^ 256`, Core's wrapped work of a
    block chain is its work.
  * `preferredBlockChain_iff_coreBlockChainWork`,
    `preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork`: when every
    valid candidate has work below `2 ^ 256`, block-chain preference with
    Core's wrapped work is preference with the unbounded work, with or
    without a tie break.
  * `ValidChain.mainnet_blockChainWork_lt_of_length_le`: a valid mainnet
    block chain of at most 216,063 blocks has work below `2 ^ 256`.
  * `ValidChain.mainnet_coreBlockChainWork_lt_iff_of_length_le`: for two such
    chains, comparing Core's wrapped work is comparing work.
  * `mainnet_preferredBlockChain_iff_coreBlockChainWork_of_length_le`,
    `mainnet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le`:
    among mainnet candidates of at most 216,063 blocks each, block-chain
    preference with Core's wrapped work is preference with the unbounded
    work, with or without a tie break.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- Core's wrapped `nChainWork` of a block chain: the 256-bit accumulation of
the work of its headers. -/
def coreBlockChainWork (blocks : List Block) : Nat :=
  coreChainWork (blockChainHeaders blocks)

/-- A block chain has as many headers as blocks. -/
theorem blockChainHeaders_length (blocks : List Block) :
    (blockChainHeaders blocks).length = blocks.length := by
  simp [blockChainHeaders]

/-- If a block chain's work is below `2 ^ 256`, Core's wrapped work of it
equals its work. -/
theorem coreBlockChainWork_eq_of_lt {blocks : List Block} (h : blockChainWork blocks < 2 ^ 256) :
    coreBlockChainWork blocks = blockChainWork blocks :=
  coreChainWork_eq_chainWork_of_lt h

variable {pow : PowParams} {params : ChainParams}

/-- If every valid candidate has work below `2 ^ 256`, a chain is a preferred
block chain exactly when it is preferred among valid block chains with
Core's wrapped `nChainWork` as the work. -/
theorem preferredBlockChain_iff_coreBlockChainWork {candidates : Set (List Block)}
    {chain : List Block}
    (hwork : ∀ other ∈ candidates, ValidChain pow params other → blockChainWork other < 2 ^ 256) :
    PreferredBlockChain pow params candidates chain ↔
      Preferred coreBlockChainWork (ValidChain pow params) candidates chain :=
  preferred_iff_of_work_eq fun other hother hv =>
    (coreBlockChainWork_eq_of_lt (hwork other hother hv)).symm

/-- If every valid candidate has work below `2 ^ 256`, a chain is preferred
among valid block chains with a tie break exactly when it is preferred with
the same tie break and Core's wrapped `nChainWork` as the work. -/
theorem preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork
    {candidates : Set (List Block)} {chain : List Block} {before : List Block → List Block → Prop}
    (hwork : ∀ other ∈ candidates, ValidChain pow params other → blockChainWork other < 2 ^ 256) :
    PreferredWithTieBreak blockChainWork (ValidChain pow params) before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain pow params) before candidates chain :=
  preferredWithTieBreak_iff_of_work_eq fun other hother hv =>
    (coreBlockChainWork_eq_of_lt (hwork other hother hv)).symm

/-- A valid mainnet block chain of at most 216,063 blocks has work below
`2 ^ 256`. -/
theorem ValidChain.mainnet_blockChainWork_lt_of_length_le {blocks : List Block}
    (hv : ValidChain PowParams.mainnet ChainParams.mainnet blocks) (hlen : blocks.length ≤ 216063) :
    blockChainWork blocks < 2 ^ 256 :=
  ValidHeaderChain.mainnet_chainWork_lt_of_length_le hv.validHeaderChain
    ((blockChainHeaders_length blocks).trans_le hlen)

/-- For two valid mainnet block chains of at most 216,063 blocks each, Core's
wrapped work of the first is less than the second's exactly when its work is
less. -/
theorem ValidChain.mainnet_coreBlockChainWork_lt_iff_of_length_le {blocks₁ blocks₂ : List Block}
    (hv₁ : ValidChain PowParams.mainnet ChainParams.mainnet blocks₁)
    (hlen₁ : blocks₁.length ≤ 216063)
    (hv₂ : ValidChain PowParams.mainnet ChainParams.mainnet blocks₂)
    (hlen₂ : blocks₂.length ≤ 216063) :
    coreBlockChainWork blocks₁ < coreBlockChainWork blocks₂ ↔
      blockChainWork blocks₁ < blockChainWork blocks₂ := by
  rw [coreBlockChainWork_eq_of_lt (hv₁.mainnet_blockChainWork_lt_of_length_le hlen₁),
    coreBlockChainWork_eq_of_lt (hv₂.mainnet_blockChainWork_lt_of_length_le hlen₂)]

/-- Among candidates of at most 216,063 blocks each, a chain is a preferred
mainnet block chain exactly when it is preferred among valid mainnet block
chains with Core's wrapped `nChainWork` as the work. -/
theorem mainnet_preferredBlockChain_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredBlockChain PowParams.mainnet ChainParams.mainnet candidates chain ↔
      Preferred coreBlockChainWork (ValidChain PowParams.mainnet ChainParams.mainnet)
        candidates chain :=
  preferredBlockChain_iff_coreBlockChainWork fun other hother hv =>
    hv.mainnet_blockChainWork_lt_of_length_le (hlen other hother)

/-- Among candidates of at most 216,063 blocks each, a chain is preferred
among valid mainnet block chains with a tie break exactly when it is
preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem mainnet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block} {before : List Block → List Block → Prop}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredWithTieBreak blockChainWork (ValidChain PowParams.mainnet ChainParams.mainnet)
        before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain PowParams.mainnet ChainParams.mainnet)
        before candidates chain :=
  preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork fun other hother hv =>
    hv.mainnet_blockChainWork_lt_of_length_le (hlen other hother)

end BtcLean.Consensus
