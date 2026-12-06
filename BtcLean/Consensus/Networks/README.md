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
| BIP94 timewarp check, `time-timewarp-attack`, `MAX_TIMEWARP` (`validation.cpp:4186-4195`) | `HeaderContext.timewarpRule`, `headerRuleBip94`, `ValidHeaderChainBip94` (`Timewarp.lean`) | added beside the header rule |
| Signet block solution, `bad-signet-blksig` (`signet.cpp:124-151`, `validation.cpp:4012-4014`) | none | open |

## The BIP94 timewarp check

`Timewarp.lean` states the check and adds it beside the header rule rather
than inside it: putting it in `HeaderChainParams.headerRule` would change the
statement of `headerRule_holds_iff` and every theorem that unfolds it. With
`enforce_BIP94` clear the combined rule is the header rule, so nothing proved
about mainnet, testnet3 or signet changes; with it set the combined chain
predicate implies `ValidHeaderChain`, so every theorem about valid header
chains applies to testnet4 and regtest.

Checked claims:

- `HeaderContext.timewarpRule_holds_iff`: under BIP94 a header at a period
  boundary is accepted exactly when its time plus 600 seconds is at least its
  parent's.
- `HeaderChainParams.headerRuleBip94_holds_iff_of_not_bip94`,
  `HeaderChainParams.mainnet_headerRuleBip94_holds_iff`: without BIP94, in
  particular on mainnet, the combined rule is the header rule.
- `ValidHeaderChainBip94.validHeaderChain`,
  `validHeaderChainBip94_iff_of_not_bip94`,
  `mainnet_validHeaderChainBip94_iff`: the combined chain predicate implies
  `ValidHeaderChain`, and equals it without BIP94.

The definition change that would make the check part of the main rule, left
to the owner: add
`Rule.contramap (fun input => HeaderContext.onTop input.1 input.2) (HeaderContext.timewarpRule P.pow)`
to the list in `HeaderChainParams.headerRule`, add the timewarp conjunct to
`headerRule_holds_iff`, and repair the proofs that destructure that
statement (`ValidHeaderChain.timestampsAfterMedian` and the others in
`HeaderChain/Valid.lean` that read `.2.2.2.1` and similar positions).

Why it matters: testnet4 and regtest headers are accepted by a stated rule
that includes the check Core makes, without changing any statement about
mainnet.

## Signet's block solution

Core checks, in `CheckBlock`, that every signet block except genesis carries
a solution to the network's challenge script
([`signet.cpp` lines 68–151](https://github.com/bitcoin/bitcoin/blob/v28.0/src/signet.cpp#L68-L151)):
it finds the witness commitment output of the coinbase, removes the signet
section (`ecc7daa2`) from it, recomputes a merkle root with the modified
coinbase, builds a virtual transaction spending an output locked by the
challenge with the block's version, previous hash, that merkle root and time
pushed in its scriptSig, and verifies the extracted scriptSig and witness
against the challenge under the block script flags. The tree has the script
interpreter this needs, but not the commitment-section extraction, the
modified merkle root, or the virtual transactions, so the check is not
stated. `ChainParams.signetChallenge` holds the default challenge for when it
is. Until then `BlockConnects` with the signet parameters accepts blocks
Core rejects with `bad-signet-blksig`; the header rule is unaffected.

## Evidence

`Tests/NetworkHeaders.lean` runs the combined header rule under `lake test`
on real testnet3 headers up to block 2,873,500 (pinned from Core's
`defaultAssumeValid`), including minimum-difficulty blocks and blocks whose bits
come from the walk back past one, and on real testnet4 headers around the
period boundary 40,320, where the retarget starts from the first block's
bits and the timewarp check applies; a header moved 601 seconds before its
parent fails it. Signet headers around 2,016 run with
`BTCLEAN_NETWORK_HEADERS=1`. Regtest has no public chain; `Tests/Networks.lean`
mines a 144-header regtest chain at elaboration time and checks the timewarp
check at its first period boundary.
