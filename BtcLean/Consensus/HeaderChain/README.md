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
when it extends the head of the list, its proof of work holds,
`HeaderContext.chainRule` holds with `requiredBits` instantiated by
`getNextWorkRequired`, and the BIP94 timewarp check
`HeaderContext.timewarpRule` (`time-timewarp-attack`) holds; the last
accepts every header when `enforceBip94` is clear, as on mainnet. `HeaderContext` (height of the new header) and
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
  returns its bits, its time is after the median time past, the version
  rule holds at height `previous.length`, and under BIP94 a header at a
  period boundary is at most 600 seconds before its parent.
- `HeaderChainParams.headerRule_link`, `headerRule_proofOfWork`,
  `headerRule_requiredBits`, `headerRule_medianTimePast`,
  `headerRule_version`, `headerRule_timewarp`: the six conjuncts by name;
  the proofs of `HeaderChain/Valid.lean` use these rather than positions in
  the conjunction.
- `HeaderChainParams.headerRule_holds_iff_of_not_bip94`: without BIP94, as
  on mainnet, the rule is the first five conjuncts.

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
- `ValidHeaderChain.permittedDifficultyTransition`: for any parameters
  satisfying `PowParams.RetargetArithmeticBounded` whose genesis header has
  valid proof of work, each header's bits pass
  `PermittedDifficultyTransition` after its parent's; the mainnet theorem
  is its instance. `ValidHeaderChain.bits_eq_of_getElem?_of_not_boundary`
  supplies the BIP94 side condition: without minimum difficulty blocks the
  first header of a period carries the bits of its last header.
  `ValidHeaderChain.parent_target_le_powLimit` gives the parent's target
  bound.
- `ValidHeaderChain.chainWork_lt_cons`: a valid extension has strictly more
  work.
- `coreChainWork_eq_chainWork_of_lt`, `ValidHeaderChain.length_mul_le_chainWork`:
  Core's wrapped `nChainWork` equals `chainWork` below `2 ^ 256`; no bound
  independent of length exists, since every header of a valid mainnet chain
  adds at least `2 ^ 32`. `WorkBound.lean` bounds the work by length.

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
- `HeaderChainParams.preferredHeaderChain_iff_coreChainWork`,
  `HeaderChainParams.preferredWithTieBreak_iff_coreChainWork`: when every
  valid candidate has work below `2 ^ 256`, preference with Core's wrapped
  work is preference with the unbounded work, with or without a tie break.
  No length bound is assumed.

Why it matters: this is the consensus part of which chain a node follows.
Ties are broken by a node-supplied order (`PreferredWithTieBreak` in
`Consensus/ForkChoice.lean`); `nMinimumChainWork`, `assumevalid`,
checkpoints, `invalidateblock` and `preciousblock` are local and are not
modelled.

### `BtcLean.Consensus.HeaderChain.WorkBound`

Proves that a valid mainnet header chain of at most 216,063 headers has
work below `2 ^ 256`, so that for such chains Core's wrapped `nChainWork`
comparison is the chain-work comparison with no further hypothesis. The
upper bound used, `HeaderChainParams.mainnetMaxChainWork n`, is an upper
bound on the work of a valid chain of length `n`; it is at least `2 ^ 256`
at 216,064 headers, so the argument reaches no further. That a valid chain
attains the bound is argued in prose and not proved. An earlier argument
divides the target plus one by at most `131076 / 2 ^ 15`, a little over 4,
per retarget and reaches 209,664 headers (103 retargets); its theorems are
kept, but the fork-choice corollaries now use the 216,063-header bound and
nothing in the tree uses the 209,664-header forms. The exact argument
iterates the retarget rule itself: `HeaderChainParams.mainnetMinimalTarget k`
is a lower bound on the target after `k` retargets, the smallest the
retarget rule can produce, and `HeaderChainParams.mainnetMaxChainWork n`
sums the work of those targets over `n` heights. The kernel evaluates
it.

Checked claims:

- `Pow.blockProof_le_of_deriveTarget`, `Pow.blockProof_0x01010000`: a
  header that passes the range check has work at most `2 ^ 255`, and target
  1 (`0x01010000`) has exactly that work, so validity of each header alone
  bounds only two-header chains.
- `ValidHeaderChain.mainnet_genesis_target`,
  `ValidHeaderChain.mainnet_target_add_one_lower`: with genesis target
  `G = 0xffff * 2 ^ 208`, a header with `k` retargets below it has target
  `t` with `(G + 1) * 2 ^ (15 * k) ≤ 131076 ^ k * (t + 1)`.
- `ValidHeaderChain.mainnet_chainWork_lt`: a valid mainnet chain of at most
  209,664 headers has work below `2 ^ 256`.
- `ValidHeaderChain.mainnet_coreChainWork_eq`,
  `ValidHeaderChain.mainnet_coreChainWork_lt_iff`,
  `HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork`: for
  such chains Core's wrapped work equals the chain work, the two
  comparisons agree, and header-chain preference with either work is the
  same. Superseded by the 216,063-header forms below.
- `ValidHeaderChain.mainnet_minimalTarget_le`,
  `ValidHeaderChain.mainnet_chainWork_le_maxChainWork`: a header with `k`
  retargets below it has a target at least `mainnetMinimalTarget k`, so a
  valid mainnet chain's work is at most `mainnetMaxChainWork` of its
  length.
- `HeaderChainParams.mainnetMaxChainWork_216063_lt`,
  `HeaderChainParams.pow_le_mainnetMaxChainWork_216064`: that bound is
  below `2 ^ 256` at 216,063 headers and at least `2 ^ 256` at 216,064.
- `ValidHeaderChain.mainnet_chainWork_lt_of_length_le`: a valid mainnet
  chain of at most 216,063 headers has work below `2 ^ 256`.
- `ValidHeaderChain.mainnet_coreChainWork_eq_of_length_le`,
  `ValidHeaderChain.mainnet_coreChainWork_lt_iff_of_length_le`,
  `HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork_of_length_le`,
  `HeaderChainParams.mainnet_preferredWithTieBreak_iff_coreChainWork_of_length_le`:
  for chains of at most 216,063 headers Core's wrapped work equals the
  chain work, the two comparisons agree, and header-chain preference with
  either work is the same, with or without a tie break.
- `HeaderChainParams.mainnet_setCompact_calculateNextWorkRequired_of_compressed`,
  `HeaderChainParams.mainnetMinimalTarget_107`: a period of at most 302,400
  seconds takes the smallest target after `k` retargets to the smallest
  after `k + 1`, so the retarget rule admits every step of the bound; after
  107 retargets the smallest target is 1023 (`0x0203ff00`).

Decision (chain-work wrap): the argument that the rules do not bound a
valid chain's work below `2 ^ 256` past 216,063 headers is prose, not a
proof; what is proved is the upper bound, its crossing of `2 ^ 256`, and
the retarget step. The timestamp rule only requires each
header's time to exceed the median of the previous 11, and `time-too-new`
is not a validity rule, so header times may rise by one second every six
headers: each of the first 107 periods then spans 336 to 338 seconds, under
the 302,400 that clamps the retarget to its smallest timespan, and header
216,063 is 36,013 seconds after genesis. The 32-bit time field bounds a
valid chain only to about `11 * 2 ^ 32` headers, since the median time past
rises at least once every 11 headers. A chain of 216,064 headers with the
minimal-target bits and those times meets every header rule except the
hash condition, and its work would be at least `2 ^ 256`. The chain cannot be
written down, because its hashes would have to be that work, so the
counterexample is documented in `WorkBound.lean` and its retarget and
work parts are checked. Statements about Core's comparison on longer
chains, today's included, keep `chainWork headers < 2 ^ 256` as a
hypothesis about the size of real chains (mainnet's work is below
`2 ^ 100`). `HeaderChain/MaxChainWork.lean` states the bound for any
retargeting parameters, minimum-difficulty blocks included, and
`Networks/WorkBound.lean` instantiates it for the test networks.

Why it matters: fork choice in Core compares wrapped 256-bit sums, and this
is the range of mainnet chain lengths in which that comparison is proved to
be the unbounded one from the validity rules alone.

### `BtcLean.Consensus.HeaderChain.MaxChainWork`

States the minimal-target argument for any `HeaderChainParams`.
`HeaderChainParams.minimalTarget P k` iterates the retarget over the
smallest clamped timespan from the genesis target, and
`HeaderChainParams.maxChainWork P n` sums the work of those targets over
`n` heights, an upper bound on the work of a valid chain of length `n`.
The hypotheses are `RetargetArithmeticBounded`, a genesis header that
meets its proof-of-work rule, and a clear no-retargeting flag. What
carries the bound is a lower bound on each header's target, from the
retarget rule; the limit alone gives only a target of at least 1. The
minimum-difficulty rule does not weaken it: a minimum-difficulty header
carries the limit's encoding, whose target is at least every minimal
target, and the minimum-difficulty walk returns the bits of an earlier
header of the same period. The BIP94 retarget base, the first header of
the period, is in the period too.

Checked claims:

- `PowParams.minDifficultyWalk_eq_some`: the walk from height `h` returns
  the bits of a header at most `h % interval` places down, so in the same
  period.
- `HeaderChainParams.minimalTarget_le_setCompact_powLimitCompact`: every
  minimal target is at most the decoded limit encoding.
- `ValidHeaderChain.minimalTarget_le`,
  `ValidHeaderChain.blockProof_le_minimalTarget`,
  `ValidHeaderChain.chainWork_le_maxChainWork`: a header with `k`
  retargets below it has a target at least `minimalTarget P k` and work at
  most that target's work, and a valid chain's work is at most
  `maxChainWork` of its length.
- `HeaderChainParams.maxChainWork_succ`, `HeaderChainParams.maxChainWork_mono`:
  the bound grows by one smallest-target work per header.
- `ValidHeaderChain.chainWork_lt_of_maxChainWork_lt`: if the bound at `n`
  is below `2 ^ 256`, so is the work of every valid chain of at most `n`
  headers.
- `HeaderChainParams.mainnet_minimalTarget`,
  `HeaderChainParams.mainnet_maxChainWork`: on mainnet these are
  `mainnetMinimalTarget` and `mainnetMaxChainWork`.

Why it matters: the test networks run the same fork choice with the same
256-bit accumulator, and this gives each of them a length below which
Core's comparison is the unbounded one (`Networks/WorkBound.lean`).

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
