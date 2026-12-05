# BtcLean/Consensus/Header

The header rules of Bitcoin Core v28.0's `ContextualCheckBlockHeader`
(`src/validation.cpp:4159-4211`) that depend on time and version: the
median time past, `time-too-old`, `time-too-new` and `bad-version`, and a
rule that composes them with a required `nBits` supplied as a parameter.
The rules read a `HeaderContext`: the height the header would have, the
header, and its parent with the parent's ancestors, tip-first. That context
is not authenticated. Nothing here checks that the predecessors are
hash-linked or that the height is the header's real height; heights are
not authenticated anywhere in this directory.

### `BtcLean.Consensus.Header.MedianTimePast`

`medianTimePast previous` is `CBlockIndex::GetMedianTimePast`
(`src/chain.h:276-290`): the timestamps of the first eleven headers of a
tip-first list, sorted, and the element at index `n / 2`. A list shorter
than eleven uses all of its headers and the same index, so for an even count
the upper middle element is taken. Core never computes the median of no
timestamps; here `median []` is `0`.

Checked claims:

- `le_median_iff`: a value is at most the median of a nonempty list exactly
  when at most `length / 2` of its elements are smaller.
- `median_mem` and `medianTimePast_mem`: the median is one of the values;
  the median time past of a nonempty list is the timestamp of one of its
  first eleven headers.
- `medianTimePast_take` and `medianTimePast_eq_of_take_eq`: the median time
  past depends only on the first eleven headers.
- `medianTimePast_le_cons`: putting on top a header whose time is greater
  than the list's median time past does not lower the median time past.

Why it matters: the median time past is the clock BIP113 time locks are
measured against and the lower bound on every header's time. Fork choice
compares chains whose tips are headers checked against it.

### `BtcLean.Consensus.Header.HeaderContext`

`HeaderContext` is the data the contextual header rules read: `height`,
`previous` (tip-first) and `header`. It has no clock field: the clock is a
property of the node, not of the chain.

Why it matters: one input type lets the timestamp, version and difficulty
rules be stated separately and conjoined with the `Rule` combinators.

### `BtcLean.Consensus.Header.Timestamp`

`HeaderContext.timeAfterMedianRule` is the rule `time-too-old` enforces: the
header's time is strictly greater than `medianTimePast ctx.previous`.
`futureTimeRule` is the rule `time-too-new` enforces, over an explicit clock
reading in whole seconds: the header's time is at most the clock plus
`maxFutureBlockTime` (two hours). In v28.0 that clock is the node's local
`NodeClock::now()`. The future-time rule is not a property of the chain: a
header it rejects now can pass later. `TimestampsAfterMedian` states the
`time-too-old` rule for every header of a list that has a parent in it.

Checked claims:

- `HeaderContext.timeAfterMedianRule_holds_iff` and
  `futureTimeRule_holds_iff`: each rule holds exactly when Core's rejection
  condition is false.
- `futureTimeRule_holds_of_le`: a header accepted at one clock reading is
  accepted at every later one.
- `medianTimePast_le_of_timestampsAfterMedian`: along a list that satisfies
  the timestamp rule, an earlier tip's median time past is at most a later
  tip's. The median time past is non-decreasing; it can stay the same, and
  block timestamps themselves can go down (mainnet block 156,114 is earlier
  than 156,113, and 227,931 earlier than 227,930).

Why it matters: monotone median time past is the property that makes a
satisfied BIP113 time lock stay satisfied on every extension of the chain.
The chain/clock split keeps the one node-dependent check out of statements
about chains.

### `BtcLean.Consensus.Header.Version`

`HeaderVersionParams.versionRule` is the rule `bad-version` enforces: the
signed version is at least 2 from the BIP34 height, 3 from the BIP66 height,
and 4 from the BIP65 height, each a `Rule.atHeight` gate over the header's
height. `BlockHeader.signedVersion` reads the version field as Core's
`int32_t nVersion`, so a word with the top bit set is negative.
`HeaderVersionParams.mainnet` takes BIP66 (363,725) and BIP65 (388,381) from
`ScriptFlagParams.mainnet` and BIP34 (227,931) from
`ChainParams.mainnet.bip34Height`.

Checked claims:

- `HeaderVersionParams.versionRule_holds_iff`: the rule holds exactly when
  Core's `bad-version` condition is false.
- `HeaderVersionParams.versionRule_holds_of_height_le`: a header accepted at
  some height is accepted at every lower height.
- `HeaderVersionParams.mainnet_versionRule_holds_of_lt_bip34` and the three
  `mainnet_versionRule_holds_iff_bip34`, `_bip66`, `_bip65` theorems: on
  mainnet, any version below 227,931, then at least 2, 3 and 4 from 227,931,
  363,725 and 388,381.

`Tests/HeaderTime.lean` checks the rule on the real headers on both sides of
each activation height; the activation headers hash to the block hashes Core
names in `CMainParams`, so those heights are authenticated against Core's
source.

Why it matters: the version minimums are the only header-level trace of the
BIP34, BIP66 and BIP65 soft forks, and this states them with the same heights
the script flags use.

### `BtcLean.Consensus.Header.Contextual`

`HeaderContext.chainRule requiredBits params` conjoins `bad-diffbits` (the
header's `nBits` equals `requiredBits ctx`), `time-too-old` and
`bad-version`. `HeaderContext.contextualRule` adds `time-too-new` over a
clock reading. The required `nBits` is a parameter, so this rule and the
difficulty computation (`GetNextWorkRequired`) do not depend on each other.
Left out: the checkpoint check and `assumevalid`, which are not consensus
rules; the BIP94 timewarp check, which mainnet does not enable; and proof of
work (`high-hash`), which is in `CheckBlockHeader` and not contextual.

Checked claims:

- `HeaderContext.chainRule_holds_iff`: the chain rule is the conjunction of
  the three requirements.
- `HeaderContext.contextualRule_holds_iff`: the contextual rule is the chain
  rule and the future-time rule at the given clock.
- `HeaderContext.contextualRule_holds_of_le`: a header accepted at one clock
  reading is accepted at every later one.

Why it matters: this is the contextual header judgment the header-chain
rule (`HeaderChain/Rule.lean`) applies to each header, with the difficulty
rule `getNextWorkRequired` (`Pow/Retarget.lean`) plugged in as
`requiredBits`.

### `BtcLean.Consensus.Header.LockTimeContext`

`HeaderContext.txContext` builds the `TxContext` of the block a header
belongs to: its height, its time, and `medianTimePast ctx.previous`, which
is Core's `pindexPrev->GetMedianTimePast()`, the value BIP113 measures
absolute time locks against (`src/validation.cpp:4220-4240`).

Checked claims:

- `HeaderContext.txContext_clockOrder`: a header that passes `time-too-old`
  gives a context whose median time past is at most its block time.
- `HeaderContext.finalityRules_holds_txContext_iff`: at or after activation,
  for such a header, `TxBody.finalityRules` holds exactly when median time
  past finality holds; the clock-order hypothesis of
  `TxBody.finalityRules_holds_of_le` is discharged by the header rule.
- `LockTime.past_medianTimePast_of_timestampsAfterMedian`: along a list that
  satisfies the timestamp rule, a lock time that has passed at an earlier
  tip has passed at every later tip with at least the same height.

Why it matters: the finality rules took both clocks as unrelated inputs;
this ties them to the header chain, so the clock order they assume is a
consequence of consensus rather than a hypothesis.
