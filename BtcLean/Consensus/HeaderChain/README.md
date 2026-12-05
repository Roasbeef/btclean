# BtcLean/Consensus/HeaderChain

The rule for accepting a header onto a header chain, valid header chains,
and fork choice over them. These modules join the proof-of-work leaves
(`Consensus/Pow/`) and the header time and version leaves
(`Consensus/Header/`), which were written independently, into Bitcoin Core
v28.0's `AcceptBlockHeader` (`src/validation.cpp:4280-4370`):
`CheckBlockHeader` (lines 3909-3916), the parent link, and
`ContextualCheckBlockHeader` (lines 4159-4211). Fork choice follows
`CBlockIndexWorkComparator` (`src/node/blockstorage.cpp:155-172`) and
`FindMostWorkChain` (`src/validation.cpp:3240-3298`).

A chain here is a tip-first list of headers. The header placed on top of a
list gets the list's length as its height, so genesis is at height 0. Header
validity is not block validity: nothing here reads a transaction.

### `BtcLean.Consensus.HeaderChain.Params`

`HeaderChainParams` holds what the header rule reads: the proof-of-work
parameters, the version deployment heights, and the genesis header. It lives
in its own module so that `ChainParams` does not import the proof-of-work
layer. `HeaderChainParams.mainnet` is built from `PowParams.mainnet` and
`ChainParams.mainnet`; the version rule's BIP34 height is now
`ChainParams.mainnet.bip34Height` rather than a literal.

Checked claims:

- `HeaderVersionParams.ofChainParams_mainnet`: the version heights built
  from `ChainParams.mainnet` are `HeaderVersionParams.mainnet`.
- `HeaderChainParams.mainnet_genesis_hash`,
  `HeaderChainParams.mainnet_genesis_prevBlockHash`: the genesis header
  hashes to Core's `hashGenesisBlock` and has a zero previous-block hash.
- `HeaderChainParams.mainnet_genesis_proofOfWork`: the genesis header
  satisfies the mainnet proof-of-work rule, checked by the kernel.

Why it matters: every header rule below takes all its numbers from this one
record, and the genesis proof-of-work theorem lets the facts about a valid
chain cover all of its headers.

### `BtcLean.Consensus.HeaderChain.Rule`

`HeaderChainParams.headerRule` accepts a header on top of a tip-first list
when it extends the head of the list, its proof of work holds, and
`HeaderContext.chainRule` holds with `requiredBits` instantiated by
`getNextWorkRequired`. `HeaderContext` (height of the new header) and
`DifficultyContext` (height of the previous head) carry the same data and
convert into each other by adding or subtracting one. The local-clock rule
`time-too-new` stays separate.

Checked claims:

- `DifficultyContext.toHeaderContext_toDifficultyContext`,
  `HeaderContext.toDifficultyContext_toHeaderContext`: the conversions are
  inverse, the second for a positive height.
- `HeaderContext.onTop_prevHeight_add_one`: on a nonempty list the previous
  height plus one is the new header's height, the list's length; the two
  leaves' height conventions agree.
- `HeaderChainParams.bitsRule_requiredBits_holds_iff`: the instantiated bits
  rule is exactly the proof-of-work leaf's `requiredBitsRule`.
- `HeaderChainParams.headerRule_holds_iff`: the rule holds exactly when the
  header extends the head, its proof of work holds, `getNextWorkRequired`
  returns its bits, its time is after the median time past, and the version
  rule holds at height `previous.length`.

Why it matters: this is the single statement of when a header may join a
chain, against which header sync and later block connection are checked.

### `BtcLean.Consensus.HeaderChain.Valid`

`ValidHeaderChain P headers` holds for a list ending in `P.genesis` in which
every other header satisfies the header rule against the headers below it;
`checkHeaderChain` decides it.

Checked claims:

- `HeaderChainParams.checkHeaderChain_iff`: the checker decides validity.
- `ValidHeaderChain.proofOfWork`, `ValidHeaderChain.target_le_powLimit`:
  every header has valid proof of work and a target at most `powLimit`.
- `ValidHeaderChain.isChain`, `ValidHeaderChain.tip_commits`: a valid chain
  is hash-linked down to genesis, so two valid chains of equal length with
  the same tip hash are equal or exhibit a double-SHA-256 collision.
- `ValidHeaderChain.medianTimePast_le`: the median time past never
  decreases along a valid chain.
- `ValidHeaderChain.bits_eq_of_not_boundary`,
  `ValidHeaderChain.bits_eq_of_boundary`: off a boundary a header keeps its
  parent's bits; at a boundary it carries the retarget.
- `ValidHeaderChain.mainnet_target_bounds`,
  `ValidHeaderChain.mainnet_permittedDifficultyTransition`: on mainnet each
  target is within a factor of four of its parent's, up to the compact
  rounding, and passes `PermittedDifficultyTransition`.
- `ValidHeaderChain.chainWork_lt_cons`: a valid extension has strictly more
  work.
- `coreChainWork_eq_chainWork_of_lt`, `ValidHeaderChain.length_mul_le_chainWork`:
  Core's wrapped `nChainWork` equals `chainWork` below `2 ^ 256`; no
  unconditional bound exists, since every header of a valid mainnet chain
  adds at least `2 ^ 32`.

Why it matters: these are the properties fork choice and BIP113 time locks
assume of the chain they read.

### `BtcLean.Consensus.HeaderChain.ForkChoice`

`HeaderChainParams.PreferredHeaderChain` instantiates the generic
`Preferred` of `Consensus/ForkChoice.lean` with `chainWork` and
`ValidHeaderChain`.

Checked claims:

- `HeaderChainParams.preferredHeaderChain_extend`: a valid header on a
  preferred chain gives strictly more work, and with the extension as a
  candidate the old chain is not preferred and the extension is.
- `HeaderChainParams.PreferredHeaderChain.chainWork_eq`: two preferred
  chains have equal work.
- `HeaderChainParams.preferredHeaderChain_union_iff`,
  `HeaderChainParams.not_preferredHeaderChain_of_lt`,
  `HeaderChainParams.exists_preferredHeaderChain`: adding candidates with no
  more work leaves preference unchanged, a valid candidate with more work
  displaces the current chain, and a finite set with a valid chain has a
  preferred one.
- `HeaderChainParams.isPreferredHeaderChain_iff`: the checker decides
  preference over a candidate list.
- `coreChainWork_lt_iff`: below `2 ^ 256` Core's wrapped comparison is the
  chain-work comparison.

Why it matters: this is the consensus part of which chain a node follows.
Ties, `nMinimumChainWork`, `assumevalid`, checkpoints, `invalidateblock` and
`preciousblock` are local and are not modelled.

## Evidence

`Tests/HeaderChain.lean` checks that genesis alone and genesis with block 1
are valid mainnet chains, the second with more work and preferred; that
mutations of block 1 and of a synthetic chain are each rejected by the
targeted part of the rule; that mainnet headers 156,114 to 156,124 pass the
composed rule with their real eleven-header windows; that the retargets at
32,256 and 870,912 pass with stand-in windows; and a synthetic fork-choice
example. Headers outside the inlined ones are replaced by stand-ins of the
right count, so those runs assume they form a valid chain; heights are not
authenticated.
