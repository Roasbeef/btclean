import BtcLean.Consensus.BlockChainWorkBound
import BtcLean.Consensus.Networks.WorkBound
/-!
  # Block-chain fork choice under Core's 256-bit work on the test networks

  `Consensus/BlockChainWorkBound.lean` shows that block-chain preference with
  Core's wrapped `nChainWork` is preference with the unbounded work when
  every valid candidate has work below `2 ^ 256`, and discharges that
  hypothesis on mainnet from the length of the candidates. This module does
  the same for testnet3, testnet4, signet and regtest, from the header-level
  bounds of `Networks/WorkBound.lean`: a valid block chain's headers form a
  valid header chain of the same length (`ValidChain.validHeaderChain`).

  * Testnet3 and testnet4: candidates of at most 216,063 blocks each.
  * Signet: candidates of at most 226,007 blocks each.
  * Regtest: the work of a valid chain is exactly twice its length, so
    candidates of fewer than `2 ^ 255` blocks each.

  Checked claims:

  * `ValidChain.testnet3_blockChainWork_lt_of_length_le`,
    `ValidChain.testnet4_blockChainWork_lt_of_length_le`,
    `ValidChain.signet_blockChainWork_lt_of_length_le`: a valid testnet3 or
    testnet4 block chain of at most 216,063 blocks, or a valid signet block
    chain of at most 226,007 blocks, has work below `2 ^ 256`.
  * `ValidChain.regtest_blockChainWork_eq`,
    `ValidChain.regtest_blockChainWork_lt_of_length_lt`: a valid regtest
    block chain has work exactly twice its number of blocks, so below
    `2 ^ 256` when it has fewer than `2 ^ 255` blocks.
  * `ValidChain.testnet3_coreBlockChainWork_lt_iff_of_length_le` and the
    testnet4, signet and regtest forms: for two valid chains within the
    network's length bound, comparing Core's wrapped work is comparing work.
  * `testnet3_preferredBlockChain_iff_coreBlockChainWork_of_length_le`,
    `testnet3_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le`
    and the testnet4, signet and regtest (`_of_length_lt`) forms: among
    candidates within the network's length bound, block-chain preference
    with Core's wrapped work is preference with the unbounded work, with or
    without a tie break.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- A valid testnet3 block chain of at most 216,063 blocks has work below
`2 ^ 256`. -/
theorem ValidChain.testnet3_blockChainWork_lt_of_length_le {blocks : List Block}
    (hv : ValidChain PowParams.testnet3 ChainParams.testnet3 blocks)
    (hlen : blocks.length ≤ 216063) :
    blockChainWork blocks < 2 ^ 256 :=
  ValidHeaderChain.testnet3_chainWork_lt_of_length_le hv.validHeaderChain
    ((blockChainHeaders_length blocks).trans_le hlen)

/-- For two valid testnet3 block chains of at most 216,063 blocks each, Core's
wrapped work of the first is less than the second's exactly when its work is
less. -/
theorem ValidChain.testnet3_coreBlockChainWork_lt_iff_of_length_le {blocks₁ blocks₂ : List Block}
    (hv₁ : ValidChain PowParams.testnet3 ChainParams.testnet3 blocks₁)
    (hlen₁ : blocks₁.length ≤ 216063)
    (hv₂ : ValidChain PowParams.testnet3 ChainParams.testnet3 blocks₂)
    (hlen₂ : blocks₂.length ≤ 216063) :
    coreBlockChainWork blocks₁ < coreBlockChainWork blocks₂ ↔
      blockChainWork blocks₁ < blockChainWork blocks₂ := by
  rw [coreBlockChainWork_eq_of_lt (hv₁.testnet3_blockChainWork_lt_of_length_le hlen₁),
    coreBlockChainWork_eq_of_lt (hv₂.testnet3_blockChainWork_lt_of_length_le hlen₂)]

/-- Among candidates of at most 216,063 blocks each, a chain is a preferred
testnet3 block chain exactly when it is preferred among valid testnet3 block
chains with Core's wrapped `nChainWork` as the work. -/
theorem testnet3_preferredBlockChain_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredBlockChain PowParams.testnet3 ChainParams.testnet3 candidates chain ↔
      Preferred coreBlockChainWork (ValidChain PowParams.testnet3 ChainParams.testnet3)
        candidates chain :=
  preferredBlockChain_iff_coreBlockChainWork fun other hother hv =>
    hv.testnet3_blockChainWork_lt_of_length_le (hlen other hother)

/-- Among candidates of at most 216,063 blocks each, a chain is preferred
among valid testnet3 block chains with a tie break exactly when it is
preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem testnet3_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    {before : List Block → List Block → Prop}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredWithTieBreak blockChainWork (ValidChain PowParams.testnet3 ChainParams.testnet3)
        before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain PowParams.testnet3 ChainParams.testnet3)
        before candidates chain :=
  preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork fun other hother hv =>
    hv.testnet3_blockChainWork_lt_of_length_le (hlen other hother)

/-- A valid testnet4 block chain of at most 216,063 blocks has work below
`2 ^ 256`. -/
theorem ValidChain.testnet4_blockChainWork_lt_of_length_le {blocks : List Block}
    (hv : ValidChain PowParams.testnet4 ChainParams.testnet4 blocks)
    (hlen : blocks.length ≤ 216063) :
    blockChainWork blocks < 2 ^ 256 :=
  ValidHeaderChain.testnet4_chainWork_lt_of_length_le hv.validHeaderChain
    ((blockChainHeaders_length blocks).trans_le hlen)

/-- For two valid testnet4 block chains of at most 216,063 blocks each, Core's
wrapped work of the first is less than the second's exactly when its work is
less. -/
theorem ValidChain.testnet4_coreBlockChainWork_lt_iff_of_length_le {blocks₁ blocks₂ : List Block}
    (hv₁ : ValidChain PowParams.testnet4 ChainParams.testnet4 blocks₁)
    (hlen₁ : blocks₁.length ≤ 216063)
    (hv₂ : ValidChain PowParams.testnet4 ChainParams.testnet4 blocks₂)
    (hlen₂ : blocks₂.length ≤ 216063) :
    coreBlockChainWork blocks₁ < coreBlockChainWork blocks₂ ↔
      blockChainWork blocks₁ < blockChainWork blocks₂ := by
  rw [coreBlockChainWork_eq_of_lt (hv₁.testnet4_blockChainWork_lt_of_length_le hlen₁),
    coreBlockChainWork_eq_of_lt (hv₂.testnet4_blockChainWork_lt_of_length_le hlen₂)]

/-- Among candidates of at most 216,063 blocks each, a chain is a preferred
testnet4 block chain exactly when it is preferred among valid testnet4 block
chains with Core's wrapped `nChainWork` as the work. -/
theorem testnet4_preferredBlockChain_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredBlockChain PowParams.testnet4 ChainParams.testnet4 candidates chain ↔
      Preferred coreBlockChainWork (ValidChain PowParams.testnet4 ChainParams.testnet4)
        candidates chain :=
  preferredBlockChain_iff_coreBlockChainWork fun other hother hv =>
    hv.testnet4_blockChainWork_lt_of_length_le (hlen other hother)

/-- Among candidates of at most 216,063 blocks each, a chain is preferred
among valid testnet4 block chains with a tie break exactly when it is
preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem testnet4_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    {before : List Block → List Block → Prop}
    (hlen : ∀ other ∈ candidates, other.length ≤ 216063) :
    PreferredWithTieBreak blockChainWork (ValidChain PowParams.testnet4 ChainParams.testnet4)
        before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain PowParams.testnet4 ChainParams.testnet4)
        before candidates chain :=
  preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork fun other hother hv =>
    hv.testnet4_blockChainWork_lt_of_length_le (hlen other hother)

/-- A valid signet block chain of at most 226,007 blocks has work below
`2 ^ 256`. -/
theorem ValidChain.signet_blockChainWork_lt_of_length_le {blocks : List Block}
    (hv : ValidChain PowParams.signet ChainParams.signet blocks)
    (hlen : blocks.length ≤ 226007) :
    blockChainWork blocks < 2 ^ 256 :=
  ValidHeaderChain.signet_chainWork_lt_of_length_le hv.validHeaderChain
    ((blockChainHeaders_length blocks).trans_le hlen)

/-- For two valid signet block chains of at most 226,007 blocks each, Core's
wrapped work of the first is less than the second's exactly when its work is
less. -/
theorem ValidChain.signet_coreBlockChainWork_lt_iff_of_length_le {blocks₁ blocks₂ : List Block}
    (hv₁ : ValidChain PowParams.signet ChainParams.signet blocks₁)
    (hlen₁ : blocks₁.length ≤ 226007)
    (hv₂ : ValidChain PowParams.signet ChainParams.signet blocks₂)
    (hlen₂ : blocks₂.length ≤ 226007) :
    coreBlockChainWork blocks₁ < coreBlockChainWork blocks₂ ↔
      blockChainWork blocks₁ < blockChainWork blocks₂ := by
  rw [coreBlockChainWork_eq_of_lt (hv₁.signet_blockChainWork_lt_of_length_le hlen₁),
    coreBlockChainWork_eq_of_lt (hv₂.signet_blockChainWork_lt_of_length_le hlen₂)]

/-- Among candidates of at most 226,007 blocks each, a chain is a preferred
signet block chain exactly when it is preferred among valid signet block
chains with Core's wrapped `nChainWork` as the work. -/
theorem signet_preferredBlockChain_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    (hlen : ∀ other ∈ candidates, other.length ≤ 226007) :
    PreferredBlockChain PowParams.signet ChainParams.signet candidates chain ↔
      Preferred coreBlockChainWork (ValidChain PowParams.signet ChainParams.signet)
        candidates chain :=
  preferredBlockChain_iff_coreBlockChainWork fun other hother hv =>
    hv.signet_blockChainWork_lt_of_length_le (hlen other hother)

/-- Among candidates of at most 226,007 blocks each, a chain is preferred
among valid signet block chains with a tie break exactly when it is
preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem signet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
    {candidates : Set (List Block)} {chain : List Block}
    {before : List Block → List Block → Prop}
    (hlen : ∀ other ∈ candidates, other.length ≤ 226007) :
    PreferredWithTieBreak blockChainWork (ValidChain PowParams.signet ChainParams.signet)
        before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain PowParams.signet ChainParams.signet)
        before candidates chain :=
  preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork fun other hother hv =>
    hv.signet_blockChainWork_lt_of_length_le (hlen other hother)

/-- The work of a valid regtest block chain is exactly twice its number of
blocks. -/
theorem ValidChain.regtest_blockChainWork_eq {blocks : List Block}
    (hv : ValidChain PowParams.regtest ChainParams.regtest blocks) :
    blockChainWork blocks = 2 * blocks.length :=
  (ValidHeaderChain.regtest_chainWork_eq hv.validHeaderChain).trans
    (by rw [blockChainHeaders_length])

/-- A valid regtest block chain of fewer than `2 ^ 255` blocks has work below
`2 ^ 256`. -/
theorem ValidChain.regtest_blockChainWork_lt_of_length_lt {blocks : List Block}
    (hv : ValidChain PowParams.regtest ChainParams.regtest blocks)
    (hlen : blocks.length < 2 ^ 255) :
    blockChainWork blocks < 2 ^ 256 :=
  (ValidHeaderChain.regtest_chainWork_lt_iff hv.validHeaderChain).mpr
    ((blockChainHeaders_length blocks).trans_lt hlen)

/-- For two valid regtest block chains of fewer than `2 ^ 255` blocks each,
Core's wrapped work of the first is less than the second's exactly when its
work is less. -/
theorem ValidChain.regtest_coreBlockChainWork_lt_iff_of_length_lt {blocks₁ blocks₂ : List Block}
    (hv₁ : ValidChain PowParams.regtest ChainParams.regtest blocks₁)
    (hlen₁ : blocks₁.length < 2 ^ 255)
    (hv₂ : ValidChain PowParams.regtest ChainParams.regtest blocks₂)
    (hlen₂ : blocks₂.length < 2 ^ 255) :
    coreBlockChainWork blocks₁ < coreBlockChainWork blocks₂ ↔
      blockChainWork blocks₁ < blockChainWork blocks₂ := by
  rw [coreBlockChainWork_eq_of_lt (hv₁.regtest_blockChainWork_lt_of_length_lt hlen₁),
    coreBlockChainWork_eq_of_lt (hv₂.regtest_blockChainWork_lt_of_length_lt hlen₂)]

/-- Among candidates of fewer than `2 ^ 255` blocks each, a chain is a
preferred regtest block chain exactly when it is preferred among valid
regtest block chains with Core's wrapped `nChainWork` as the work. -/
theorem regtest_preferredBlockChain_iff_coreBlockChainWork_of_length_lt
    {candidates : Set (List Block)} {chain : List Block}
    (hlen : ∀ other ∈ candidates, other.length < 2 ^ 255) :
    PreferredBlockChain PowParams.regtest ChainParams.regtest candidates chain ↔
      Preferred coreBlockChainWork (ValidChain PowParams.regtest ChainParams.regtest)
        candidates chain :=
  preferredBlockChain_iff_coreBlockChainWork fun other hother hv =>
    hv.regtest_blockChainWork_lt_of_length_lt (hlen other hother)

/-- Among candidates of fewer than `2 ^ 255` blocks each, a chain is
preferred among valid regtest block chains with a tie break exactly when it
is preferred with the same tie break and Core's wrapped `nChainWork` as the
work. -/
theorem regtest_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_lt
    {candidates : Set (List Block)} {chain : List Block}
    {before : List Block → List Block → Prop}
    (hlen : ∀ other ∈ candidates, other.length < 2 ^ 255) :
    PreferredWithTieBreak blockChainWork (ValidChain PowParams.regtest ChainParams.regtest)
        before candidates chain ↔
      PreferredWithTieBreak coreBlockChainWork (ValidChain PowParams.regtest ChainParams.regtest)
        before candidates chain :=
  preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork fun other hother hv =>
    hv.regtest_blockChainWork_lt_of_length_lt (hlen other hother)

end BtcLean.Consensus
