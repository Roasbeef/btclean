# BtcLean/Consensus/Networks

Bitcoin Core v28.0's parameters for the networks other than mainnet, as
instances of the structures the rules already take: `PowParams`,
`ScriptFlagParams`, `ChainParams` and `HeaderChainParams`. Each value cites
its line of
[`kernel/chainparams.cpp`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/kernel/chainparams.cpp).
Minimum chain work and the assume-valid hash are node policy and are left
out, as for mainnet.

| network  | limit            | timespan | min. difficulty | BIP94 | no retarget | BIP34 / 66 / 65 / CSV / segwit           | halving |
|----------|------------------|----------|-----------------|-------|-------------|------------------------------------------|---------|
| testnet3 | `2^224 - 1`      | 14 days  | yes             | no    | no          | 21,111 / 330,776 / 581,885 / 770,112 / 834,624 | 210,000 |
| testnet4 | `2^224 - 1`      | 14 days  | yes             | yes   | no          | 1 / 1 / 1 / 1 / 1                        | 210,000 |
| signet   | `0x377ae * 2^216`| 14 days  | no              | no    | no          | 1 / 1 / 1 / 1 / 1                        | 210,000 |
| regtest  | `2^255 - 1`      | 1 day    | yes             | yes   | yes         | 1 / 1 / 1 / 1 / 0                        | 150     |

Testnet3 has one script flag exception, its BIP16 block, checked under no
flag; the others have none. The BIP30 exception list and
`BIP34_IMPLIES_BIP30_LIMIT` are mainnet's on every network, because Core's
`IsBIP30Repeat` and the limit read no chain parameter
([`validation.cpp` lines 2533 and
6304–6308](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L6304-L6308)).
Regtest's `-testactivationheight` and `-vbparams` options are not
transcribed; only its defaults are.

## The genesis blocks

`Testnet3.lean`, `Testnet4.lean`, `Signet.lean` and `Regtest.lean` build
each genesis block from Core's `CreateGenesisBlock` arguments. Testnet3,
signet and regtest reuse mainnet's coinbase transaction, so their merkle root
is mainnet's; testnet4 has its own coinbase (a 76-byte message pushed with
`OP_PUSHDATA1`, and an output to 33 zero bytes and `OP_CHECKSIG`), and its
merkle root is checked by the kernel to be that coinbase's txid.

Checked claims:

- `ChainParams.testnet3Genesis_hash`, `ChainParams.testnet4Genesis_hash`,
  `ChainParams.signetGenesis_hash`, `ChainParams.regtestGenesis_hash`: each
  genesis header hashes to Core's asserted `hashGenesisBlock`, checked by
  the kernel.
- `ChainParams.testnet4Genesis_merkleRoot`: the testnet4 merkle root field,
  Core's asserted value, is the txid of the testnet4 coinbase.
- `HeaderChainParams.testnet3_genesis_proofOfWork` and the three like it:
  each genesis header passes its network's proof-of-work rule.
- `PowParams.signet_powLimitCompact`, `PowParams.regtest_powLimitCompact`:
  the compact limits are `0x1e0377ae` and `0x207fffff`, the genesis bits.
- `PowParams.testnet3_retargetBounded`, `PowParams.testnet4_retargetBounded`,
  `PowParams.signet_retargetBounded`: the general retarget theorems of
  `Pow/Retarget.lean` apply to these three. Regtest does not satisfy
  `RetargetBounded`; it never retargets
  (`PowParams.regtest_calculateNextWorkRequired`).

`Tests/Networks.lean` checks every hash and number against Core's hex and
runs Core's `sanity_check_chainparams` (`src/test/pow_tests.cpp`) on all five
networks.

Why it matters: a header chain or a block chain on another network is the
same predicate with these numbers, and the genesis it starts from is tied by
proof to the hash every node of that network agrees on.

## What the existing rules already cover

| Core branch | Where | Status |
|-------------|-------|--------|
| `GetNextWorkRequired` minimum-difficulty branch, including the walk back to the last block not at the limit (`pow.cpp:21-36`) | `PowParams.getNextWorkRequired`, `minDifficultyWalk` | covered by the existing rule |
| `fPowNoRetargeting` (`pow.cpp:51-52`) | `PowParams.calculateNextWorkRequired` | covered by the existing rule |
| BIP94 retarget from the first block's bits (`pow.cpp:65-75`) | `PowParams.calculateNextWorkRequired` | covered by the existing rule |
| BIP94 timewarp check, `time-timewarp-attack`, `MAX_TIMEWARP` (`validation.cpp:4186-4195`) | `HeaderContext.timewarpRule` (`Header/Timewarp.lean`), a conjunct of `HeaderChainParams.headerRule` | part of the header rule |
| Signet block solution, `bad-signet-blksig` (`signet.cpp:124-151`, `validation.cpp:4012-4014`) | `signetSolutionRule` (`Consensus/SignetSolution.lean`), a conjunct of `BlockConnects` reading `ChainParams.signetChallenge` | part of the block rule |

## The BIP94 timewarp check

`HeaderContext.timewarpRule` (`Consensus/Header/Timewarp.lean`) states the
check: under `enforce_BIP94`, a header whose height is a multiple of the
interval is rejected when its time is more than 600 seconds before its
parent's. It is a conjunct of `HeaderChainParams.headerRule`, so
`ValidHeaderChain`, `BlockConnects` and `ValidChain` on testnet4 and regtest
parameters contain it, and the verdict `connectBlockVerdict` reports a block
that fails it as `header`, the name of the whole header rule. With
`enforce_BIP94` clear the conjunct accepts every header
(`headerRule_holds_iff_of_not_bip94`), so the statements about mainnet,
testnet3 and signet did not change.

`Timewarp.lean` in this directory keeps the earlier form, in which the check
was composed beside the header rule (`headerRuleBip94`,
`ValidHeaderChainBip94`), and proves each equal to the main definition on
every parameter set.

Checked claims:

- `HeaderContext.timewarpRule_holds_iff`: under BIP94 a header at a period
  boundary is accepted exactly when its time plus 600 seconds is at least its
  parent's.
- `HeaderChainParams.headerRule_timewarp`: every header the header rule
  accepts passes the timewarp check.
- `HeaderChainParams.headerRule_holds_iff_of_not_bip94`: without BIP94 the
  header rule is the conjunction of the other five checks.
- `HeaderChainParams.headerRuleBip94_holds_iff`, `validHeaderChainBip94_iff`:
  the earlier forms equal the header rule and `ValidHeaderChain` on every
  parameter set.

Why it matters: testnet4 and regtest headers are accepted by the one header
rule, which includes the check Core makes, and every theorem about valid
header chains applies to them unchanged.

## Signet's block solution

Core checks, in `CheckBlock`, that every signet block except genesis carries
a solution to the network's challenge script
([`signet.cpp` lines 68–151](https://github.com/bitcoin/bitcoin/blob/v28.0/src/signet.cpp#L68-L151)):
it finds the witness commitment output of the coinbase, removes the signet
section (`ecc7daa2`) from it, recomputes a merkle root with the modified
coinbase, builds a virtual transaction spending an output locked by the
challenge with the block's version, previous hash, that merkle root and time
pushed in its scriptSig, and verifies the extracted scriptSig and witness
against the challenge under the block script flags.
`Consensus/SignetSolution.lean` transcribes each step
(`clearSignetSection`, `decodeSignetSolution`, `signetSolution?`,
`signetToSpend`, `signetToSign`, `checkSignetBlockSolution`) and runs the
tree's `verifyScript`. `ChainParams` has an optional `signetChallenge`,
`none` by default and on mainnet, testnet3, testnet4 and regtest;
`ChainParams.signet` carries the default challenge
`defaultSignetChallenge`. `signetSolutionRule` is a conjunct of
`BlockConnects`, run right after the header rule as Core runs it in
`CheckBlock`, and reported by `connectBlockVerdict` as
`bad-signet-blksig`. Without a challenge it accepts every block, so no
statement about the other networks changed.

Checked claims:

- `signetSolutionRule_holds_of_none`, `mainnet_signetSolutionRule_holds`:
  without a challenge the rule accepts every block.
- `signetSolutionRule_holds_iff`: with a challenge it is
  `checkSignetBlockSolution` under that challenge.
- `clearSignetSection_length_le`, `clearSignetSection_length_lt`: the
  commitment script `FetchAndClearCommitmentSection` writes back is never
  longer than the one it reads, so it fits the `CountedList` bound;
  `signetSolution?` uses this and has no failure branch for a rewritten
  script that does not fit.

Why it matters: `BlockConnects` with the signet parameters rejects the
blocks Core rejects with `bad-signet-blksig`, so the block rule includes Core's
signet check.

## Freshness, supply and `MoneyRange` on these networks

`ValidChain.lean` in this directory checks the side conditions of the
general block-chain theorems on each network and states the results there.

The freshness theorems of `Consensus/ChainFreshOutpoints.lean` need
`NoTxidCollision`, `PreBip34CoinbaseRepeatsUnspent`, and a
`bip34ImpliesBip30Limit` of at most `2 ^ 31`. Every network has mainnet's
limit, 1,983,702. On testnet4, signet and regtest, BIP34 is active from
height 1, so `PreBip34CoinbaseRepeatsUnspent` has no case and the results
need only `NoTxidCollision`. Testnet3's BIP34 height is 21,111, and its
results keep both hypotheses, as mainnet's do. No other fact about mainnet
enters these proofs: neither the BIP34 hash nor the BIP30 exception blocks.

On testnet3, `PreBip34CoinbaseRepeatsUnspent` also follows from two
statements that mention only txids and scriptSigs, through the reduction of
`Consensus/PreBip34CoinbaseRepeats.lean` with an empty list of repeat pairs
(`testnet3PreBip34Repeats`) and an empty list of indications
(`testnet3PreBip34Indications`): no two coinbases at heights 1 to 21,110
have the same txid, and none of them begins with the push of a height in
[21,111, 1,983,702). The two facts about the listed pairs then have no case.
`scripts/testnet3_pre_bip34_coinbases.py` checked both statements on local
Bitcoin Core testnet3 block files from April 2018, read directly. It anchors
the chain at Core v28.0's testnet3 `BIP34Hash`, the hash of block 21,111,
walks back by previous-block hash to Core's genesis hash (21,112 blocks),
and checks every header's double SHA-256, every link, and every merkle root.
It found 21,110 distinct coinbase txids and no indication. The statements
stay hypotheses of the Lean theorems; no test in the tree reads testnet3
blocks.

The supply bound and the `MoneyRange` results of `Consensus/ValidChain.lean`
and `Consensus/InputMoneyRange.lean` need `ChainParams.SubsidyBelowMaxMoney`,
which holds exactly for halving intervals from 1 to 210,000. Testnet3,
testnet4 and signet have mainnet's interval and bound,
2,099,999,997,690,000 satoshis. Regtest halves every 150 blocks, and its
coin set never exceeds 150 times 9,999,999,989, which is 1,499,999,998,350
satoshis.

Checked claims:

- `ChainParams.testnet3_bip34ImpliesBip30Limit_le` and the three like it:
  each network's limit is at most `2 ^ 31`.
- `ValidChain.coreFresh_testnet4`, `ValidChain.createsNoUnspent_testnet4`,
  `ValidChain.fresh_testnet4`, and the same for signet and regtest: on a
  valid chain without collisions, no non-coinbase transaction creates an
  outpoint Core's running set holds, and every block whose coinbase does not
  repeat an earlier one satisfies the BIP30 condition and creates fresh
  outpoints.
- `ValidChain.coreFresh_testnet3`, `ValidChain.fresh_testnet3`: the same on
  testnet3 under `NoTxidCollision` and `PreBip34CoinbaseRepeatsUnspent`.
- `ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3`: on a valid testnet3
  chain without collisions, `PreBip34RepeatPairs` and `PreBip34Indications`
  with empty lists give `PreBip34CoinbaseRepeatsUnspent`;
  `ValidChain.coreFresh_testnet3_of_preBip34Data` and
  `ValidChain.fresh_testnet3_of_preBip34Data` restate the testnet3 results
  under those two.
- `ChainParams.testnet3_subsidyBelowMaxMoney`,
  `ChainParams.testnet4_subsidyBelowMaxMoney`,
  `ChainParams.signet_subsidyBelowMaxMoney`,
  `ChainParams.regtest_subsidyBelowMaxMoney`: each subsidy schedule pays
  less than `maxMoney`, so `ValidChain.totalValue_lt_maxMoney`,
  `ValidChain.inputsValid_iff`, `ValidChain.blockInputsValidCore_iff` and
  `ValidChain.feesRule_holds_of_inputs` apply.
- `ValidChain.totalValue_regtest_le`: the coin set after any valid regtest
  chain holds at most 1,499,999,998,350 satoshis.

Why it matters: the statements about a valid chain that the fork-choice
stack relies on (no overwrite of an unspent coin, a bounded supply, and
`MoneyRange` checks that never decide a block) hold on every network in the
tree, with fewer assumptions on the networks that activated BIP34 at
height 1.

## Work bounds

`WorkBound.lean` gives each network a header count below which a valid
chain's work is below `2 ^ 256`, so that Core's 256-bit `nChainWork`
comparison is the unbounded one. Testnet3, testnet4 and signet retarget,
so the general bound of `HeaderChain/MaxChainWork.lean` applies; its
minimum-difficulty and BIP94 cases are covered there. Testnet3 and testnet4
share mainnet's limit, timespan and genesis bits, so their bound is
mainnet's. Signet's genesis target is larger, so its bound reaches further.
`maxChainWork` is an upper bound on the work of a valid chain of a given
length; the theorems prove where it crosses `2 ^ 256`, and that a valid
chain attains it is argued, as for mainnet, but not proved. Regtest never
retargets, and its result is exact: every header carries `0x207fffff`,
whose work is 2.

| network  | work below `2 ^ 256` for at most | bound at the next length |
|----------|----------------------------------|--------------------------|
| testnet3 | 216,063 headers                  | at least `2 ^ 256`       |
| testnet4 | 216,063 headers                  | at least `2 ^ 256`       |
| signet   | 226,007 headers                  | at least `2 ^ 256`       |
| regtest  | `2 ^ 255 - 1` headers            | work exactly `2 ^ 256`   |

Checked claims:

- `ValidHeaderChain.testnet3_chainWork_lt_of_length_le`,
  `ValidHeaderChain.testnet4_chainWork_lt_of_length_le`: a valid testnet3
  or testnet4 chain of at most 216,063 headers has work below `2 ^ 256`.
- `HeaderChainParams.testnet3_maxChainWork_216063_lt`,
  `HeaderChainParams.pow_le_testnet3_maxChainWork_216064` and the testnet4
  pair: the bound is below `2 ^ 256` at 216,063 headers and at least
  `2 ^ 256` at 216,064.
- `ValidHeaderChain.signet_chainWork_lt_of_length_le`,
  `HeaderChainParams.signet_maxChainWork_226007_lt`,
  `HeaderChainParams.pow_le_signet_maxChainWork_226008`,
  `HeaderChainParams.signet_minimalTarget_112`: a valid signet chain of at
  most 226,007 headers has work below `2 ^ 256`; the bound is at least
  `2 ^ 256` at 226,008; the smallest target after 112 retargets is 887.
- `ValidHeaderChain.regtest_bits_eq`, `ValidHeaderChain.regtest_chainWork_eq`,
  `ValidHeaderChain.regtest_chainWork_lt_iff`: every header of a valid
  regtest chain carries `0x207fffff`, the chain's work is twice its length,
  and the work is below `2 ^ 256` exactly when the length is below
  `2 ^ 255`. The time rule limits a valid regtest chain to far fewer
  headers, about `11 * 2 ^ 32`, but that is not used.

Why it matters: each of these networks runs Core's fork choice over the
same 256-bit accumulator, and below these lengths the tree's fork choice
over unbounded work is the comparison Core performs.

## Block-chain fork choice on these networks

`BlockChainWorkBound.lean` composes the header bounds above with
`Consensus/BlockChainWorkBound.lean`, as that module does for mainnet: a
valid block chain's headers form a valid header chain of the same length,
so the header count bound is a block count bound. Among candidates within
the network's bound, block-chain preference with Core's wrapped
`nChainWork` picks the same chains as preference with the unbounded work.

Checked claims:

- `ValidChain.testnet3_blockChainWork_lt_of_length_le`,
  `ValidChain.testnet4_blockChainWork_lt_of_length_le`,
  `ValidChain.signet_blockChainWork_lt_of_length_le`: a valid testnet3 or
  testnet4 block chain of at most 216,063 blocks, or a valid signet block
  chain of at most 226,007 blocks, has work below `2 ^ 256`.
- `ValidChain.regtest_blockChainWork_eq`,
  `ValidChain.regtest_blockChainWork_lt_of_length_lt`: a valid regtest block
  chain has work exactly twice its number of blocks, so below `2 ^ 256`
  when it has fewer than `2 ^ 255` blocks.
- `ValidChain.testnet3_coreBlockChainWork_lt_iff_of_length_le` and its
  testnet4, signet and regtest (`_of_length_lt`) forms: for two valid
  chains within the bound, comparing Core's wrapped work is comparing work.
- `testnet3_preferredBlockChain_iff_coreBlockChainWork_of_length_le`,
  `testnet3_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le`
  and their testnet4, signet and regtest (`_of_length_lt`) forms: among
  candidates within the bound, preference with Core's wrapped work is
  preference with the unbounded work, with or without a tie break.

Why it matters: the fork-choice statements over block chains, not only
over headers, now hold with Core's 256-bit comparison on all five networks
within these lengths.

## Evidence

`Tests/NetworkHeaders.lean` runs the header rule under `lake test`
on real testnet3 headers up to block 2,873,500 (pinned from Core's
`defaultAssumeValid`), including minimum-difficulty blocks and blocks whose bits
come from the walk back past one, and on real testnet4 headers around the
period boundary 40,320, where the retarget starts from the first block's
bits and the timewarp check applies; a header moved 601 seconds before its
parent fails the timewarp conjunct. Signet headers around 2,016 run with
`BTCLEAN_NETWORK_HEADERS=1`. `Tests/SignetBlocks.lean` runs the signet
block-solution rule under `lake test` on real signet blocks 2,016 and
199,999: both pass, and a changed time or previous hash, a flipped solution
byte, a removed solution or a dropped transaction fails, while a changed
nonce, which the solution does not sign, passes. Regtest has no public chain; `Tests/Networks.lean`
mines a 144-header regtest chain at elaboration time and checks at its first
period boundary that a header 601 seconds before its parent fails the header
rule and passes it with BIP94 cleared.
