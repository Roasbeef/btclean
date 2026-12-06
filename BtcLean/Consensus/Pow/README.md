# BtcLean/Consensus/Pow

The proof-of-work rules of Bitcoin Core v28.0: the compact target encoding,
the check of a header's hash against its target, the work a target
represents, and the difficulty adjustment that fixes which target a header
must claim. Each module transcribes Core's functions, citing file and line,
and keeps Core's 256-bit wrapping wherever Core's arithmetic can wrap.
Targets are natural numbers; a hash is read as a number only here, little
endian, as `UintToArith256` reads it.

These leaves state rules over headers and supplied context. They do not
authenticate heights or ancestry: a context's height and its list of
previous headers are inputs, and a header-chain rule that composes these
supplies the linkage. Median-time-past and timestamp rules are not here.

### `BtcLean.Consensus.Pow.Compact`

`setCompact` and `getCompact` are Core's `SetCompact` and `GetCompact`
(`src/arith_uint256.cpp:175-216`). `setCompact` keeps the loss of bits
shifted past bit 255 as a reduction modulo `2 ^ 256`; `compactNegative` and
`compactOverflow` are the two flags Core reports, computed from the word
after the right shift of small exponents, as Core computes them.

Checked claims:

- `setCompact_lt`, `setCompact_add_one_lt`: a decoded target, and that
  target plus one, are below `2 ^ 256`.
- `setCompact_getCompact`: decoding the encoding of `t` gives `t` with its
  low `compactSize (getCompact t) - 3` bytes cleared.
- `setCompact_getCompact_le`, `lt_setCompact_getCompact_add`,
  `mul_le_setCompact_getCompact`: the decoded value is at most `t`, loses
  less than `256 ^ (compactSize (getCompact t) - 3)`, and keeps at least
  `2 ^ 15 / (2 ^ 15 + 1)` of `t`.
- `getCompact_setCompact_getCompact`: encoding the decoded value of an
  encoding `getCompact` produced gives that encoding back.
- `compactNegative_getCompact`, `compactOverflow_getCompact`: neither flag
  is set on an encoding `getCompact` produces.
- `setCompact_getCompact_mono`: encoding and then decoding is monotone on
  numbers below `2 ^ 256`, via `encodedSize_mono` and
  `mul_two_lt_pow_encodedSize`.
- `setCompact_getCompact_setCompact`: encoding a decoded target and
  decoding it again gives the same target, for every compact value,
  whatever its sign bit and overflow flag (`setCompact_getCompact_of_dvd`:
  a decoded target is a word below `2 ^ 23` shifted by whole bytes, so the
  bytes `getCompact` clears are already zero).
- `setCompact_le_setCompact_getCompact`: a decoded target at most `x` is at
  most the decoded encoding of `x`, which is what lets
  `PermittedDifficultyTransition` round its bounds through the encoding
  without excluding the target it compares.

Why it matters: every target a header claims passes through this encoding.
The rounding theorems are what let the difficulty-adjustment bounds be
stated about the target a header actually carries rather than the
unrounded quotient.

### `BtcLean.Consensus.Pow.Params`

`PowParams` holds the fields of `Consensus::Params` the proof-of-work
functions read: `powLimit`, the target timespan and spacing, and the flags
`fPowAllowMinDifficultyBlocks`, `fPowNoRetargeting` and `enforce_BIP94`.
`PowParams.mainnet` holds `CMainParams`'s values
(`src/kernel/chainparams.cpp:99-104`).

Checked claims:

- `PowParams.mainnet_interval`: the mainnet adjustment interval is 2016.
- `PowParams.mainnet_powLimitCompact`: the mainnet limit encodes to
  `0x1d00ffff`.

Why it matters: the composed chain parameters can include this structure
whole, and the mainnet theorems below are stated against these values.

### `BtcLean.Consensus.Pow.CheckProofOfWork`

`PowParams.checkProofOfWork` is `CheckProofOfWork` (`src/pow.cpp:137-154`):
the range check `deriveTarget` (not negative, not zero, not overflowing,
not above the limit) and the comparison of the hash, read little endian,
with the target. `PowParams.proofOfWorkRule` is the `Consensus.Rule` over a
header.

Checked claims:

- `Pow.hashToNat_lt`: a hash read as a number is below `2 ^ 256`.
- `PowParams.deriveTarget_eq_some_iff`: what the range check accepts.
- `PowParams.checkProofOfWork_iff`: the check accepts exactly when the range
  check passes and the hash is at most the target.
- `PowParams.hashToNat_le_powLimit_of_checkProofOfWork`: an accepted hash is
  at most the limit.

Why it matters: this is the rule that makes a header cost work, and the
rule a fork-choice argument assumes of every header it counts.

### `BtcLean.Consensus.Pow.Work`

`Pow.blockProof` is `GetBlockProof` (`src/chain.cpp:131-144`) in Core's form
`(~target / (target + 1)) + 1`. `Pow.chainWork` sums it over a tip-first
header list, `Chain.work` over a `Chain` segment, and `Pow.coreChainWork`
is Core's `nChainWork` accumulation, which wraps modulo `2 ^ 256`
(`src/node/blockstorage.cpp:227,441`).

Checked claims:

- `Pow.blockProof_eq_workOfTarget`, `Pow.blockProof_of_deriveTarget`: for a
  valid target, Core's form equals `2 ^ 256 / (target + 1)`.
- `Pow.blockProof_pos`, `Pow.blockProof_lt`: that work is positive and below
  `2 ^ 256`.
- `Pow.workOfTarget_antitone`: a larger target has no more work.
- `Pow.chainWork_append`, `Chain.work_append`: work adds over stacked
  segments.
- `Pow.coreChainWork_eq`: Core's wrapped accumulation is the chain work
  modulo `2 ^ 256`.

Why it matters: fork choice compares chains by this sum. Nothing here
proves a chain's work stays below `2 ^ 256`;
`Consensus/HeaderChain/WorkBound.lean` proves it for valid mainnet chains of
at most 216,063 headers, shows the rules give no bound past that, and
beyond that a fork-choice leaf that uses Core's wrapped value states the
bound as a hypothesis.

### `BtcLean.Consensus.Pow.EquivalentTime`

`PowParams.blockProofEquivalentTime` is `GetBlockProofEquivalentTime`
(`src/chain.cpp:146-160`): the difference of two `nChainWork` values times
the target spacing, modulo `2 ^ 256`, divided by the tip's block proof,
signed, and saturated at `INT64_MAX` when the quotient needs more than 63
bits. Division by a zero proof, where Core throws, returns `none`.

Checked claims:

- `PowParams.blockProofEquivalentTime_of_mul`: on a chain whose blocks all
  carry bits with positive work `w`, the equivalent time between the entries
  with work `a * w` and `c * w` is `(a - c)` times the spacing, when the
  product does not wrap and the result fits in 63 bits.

Why it matters: Core uses it only to decide whether `assumevalid` may skip
script checks (`src/validation.cpp:2483`) and whether a stale block may be
served to a peer (`src/net_processing.cpp:2034`). Neither changes which
chain is valid, so it sits beside the consensus rules rather than in them;
it is here so that Core's `GetBlockProofEquivalentTime_test` runs.

### `BtcLean.Consensus.Pow.Retarget`

`PowParams.getNextWorkRequired`, `calculateNextWorkRequired` and
`permittedDifficultyTransition` are Core's functions of those names
(`src/pow.cpp:13-135`), including the testnet minimum-difficulty branch, the
no-retargeting flag and BIP94. The timespan is measured over 2015 block
intervals, as Core measures it, and the multiplication keeps Core's
reductions modulo `2 ^ 32` and `2 ^ 256`.

Checked claims:

- `PowParams.getNextWorkRequired_of_not_boundary`,
  `PowParams.getNextWorkRequired_of_boundary`,
  `PowParams.getNextWorkRequired_eq_of_head_eq`: without minimum difficulty
  blocks, the required bits depend only on the previous header and the
  first header of the period.
- `PowParams.mainnet_retarget_bounds`: on mainnet, for a previous target at
  most the limit, the 256-bit product does not wrap and the unrounded new
  target lies within a factor of four of the old one and below the limit.
- `PowParams.mainnet_calculateNextWorkRequired_le_powLimit`: the next target
  is never above the limit.
- `PowParams.mainnet_calculateNextWorkRequired_le_mul_four`,
  `PowParams.mainnet_calculateNextWorkRequired_lower`: with the compact
  rounding, the next target is at most four times the previous one and at
  least a quarter of it less a factor `2 ^ 15 / (2 ^ 15 + 1)`.

- `PowParams.mainnet_retarget_mono`: on mainnet, for a previous target at
  most the limit, the unrounded new target does not decrease as the timespan
  grows within the clamped range.
- `PowParams.mainnet_permittedDifficultyTransition_calculateNextWorkRequired`:
  on mainnet, at a boundary, for a previous target at most the limit,
  `calculateNextWorkRequired`'s result passes
  `permittedDifficultyTransition`. Core's four `get_next_work` cases and the
  two real retargets in `Tests/Pow.lean` also check it.
- `PowParams.permittedDifficultyTransition_calculateNextWorkRequired`, with
  `PowParams.retarget_mono` and `PowParams.retarget_le_powLimit`: the same
  for any parameters satisfying `PowParams.RetargetBounded`
  (`PowParams.mainnet_retargetBounded`). The conditions are that the
  largest clamped timespan fits in 32 bits, the limit times it fits in 256
  bits, the limit fits in 256 bits, and the no-retargeting flag is set only
  together with the minimum-difficulty flag. With minimum difficulty
  blocks (testnet3, testnet4, regtest) Core's check accepts every
  transition, so the theorem holds outright. Under BIP94 without minimum
  difficulty blocks, a combination no Core network uses, the theorem takes
  the hypothesis that the first header of the period carries the previous
  header's bits; on a valid chain that hypothesis is a theorem
  (`ValidHeaderChain.bits_eq_of_getElem?_of_not_boundary`).
- `PowParams.RetargetArithmeticBounded.permittedDifficultyTransition_calculateNextWorkRequired`,
  with `PowParams.RetargetArithmeticBounded.retarget_mono` and
  `PowParams.RetargetArithmeticBounded.retarget_mono_left`: the same under
  the weaker `PowParams.RetargetArithmeticBounded`, which replaces the
  flag condition with a positive target timespan whenever the
  no-retargeting flag is set. `PowParams.RetargetBounded.retargetArithmeticBounded`
  derives it from the old predicate, and
  `PowParams.mainnet_retargetArithmeticBounded` checks mainnet by
  `decide`; the predicate is decidable, so any parameter set's instance is
  a `decide`.

Decision (no retargeting): the no-retargeting flag without the
minimum-difficulty flag is now covered. `calculateNextWorkRequired` then
returns the previous bits unchanged, and the check passes because a
decoded target is unchanged by encoding and decoding again
(`Pow.setCompact_getCompact_setCompact`). No Core network uses that
combination; regtest, the only no-retargeting network, also sets the
minimum-difficulty flag. `RetargetBounded` and its theorem are kept, and
the three older mainnet lemmas (`mainnet_retarget_mono`,
`mainnet_retarget_le_powLimit`,
`mainnet_permittedDifficultyTransition_calculateNextWorkRequired`) are
instances of the general ones and are kept with their own proofs. No new
parameter sets are defined here.

Why it matters: the bound on how fast the target can move is what limits
how much a retarget can change the work of a period, the quantity fork
choice weighs.

### `BtcLean.Consensus.Pow.DifficultyContext`

`PowParams.requiredBitsRule` is the `bad-diffbits` check of
`ContextualCheckBlockHeader` (`src/validation.cpp:4167-4168`) as a
`Consensus.Rule` over a `DifficultyContext`: the candidate header, the
previous headers newest first, and the height of the newest.

Checked claims:

- `PowParams.requiredBitsRule_holds_of_not_boundary`: off a boundary,
  without minimum difficulty blocks, the candidate keeps the previous bits.
- `PowParams.requiredBitsRule_holds_of_boundary`: at a boundary, the
  candidate carries the retarget of the previous header and the header
  `interval - 1` back.

Why it matters: a header-context rule can consume this rule directly; with
the proof-of-work rule it fixes both the target a header claims and that
its hash meets it.

## Evidence

`Tests/Pow.lean` checks every `SetCompact`/`GetCompact` case of Core's
`bignum_SetCompact`, every case of `pow_tests.cpp` except the non-mainnet
sanity checks (`GetBlockProofEquivalentTime_test` runs with its 1000 random
index triples replaced by a fixed generator's), the
genesis and block 170 headers under the proof-of-work rule, and the
retargets at heights 32256 and 870912 from their real 80-byte headers. The
heights of those headers are not authenticated.
