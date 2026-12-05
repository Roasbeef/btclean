# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [Verification ladder](../wiki/verification-ladder.md) · [ISA models](../wiki/isa-models.md)

Updated December 5, 2026. This edition describes `master` at `784ad4b`, 72 commits over the December 4 tree (`a5f0872`), pushed on December 5. On the December 4 tree every top-level Go-source theorem was vacuous (finding 42, below); the fix is in this range. The section [Status on December 5](#status-on-december-5-2026) is current, and its first part, [Start here](#start-here), is the short version for a new session; where the older material below disagrees with it, it wins. The plan is a [ladder](../wiki/verification-ladder.md): an independent Lean rule, then a Go-source proof that a btcd fork returns the same verdict, then binary proofs against the same rule. The earlier route, an instruction-level proof of the unchanged btcd ELF, led into the Go runtime and is now a later rung. Its checked leaves remain and are listed below.

Rung 1 is complete as a specification of Script, and since this batch it also states block acceptance. The independent Lean `ScriptCheck` is built from script numbers, SHA-1, RIPEMD-160 and HASH160, secp256k1 with key parsing and BIP340 verification, ECDSA with strict (BIP66) and lax DER parsing, the legacy, BIP143 and BIP341 signature hashes with the BIP342 extension and the Taproot script-path commitment, the interpreter core, and the spend modes with `scriptCheck (flags : Flags) : ScriptCheck`. The complete rule agrees with Bitcoin Core v28.0 data: 1,207 of 1,207 rows of `script_tests.json` (verdict and error name, the 457 policy-flag rows included), 120 of 120 rows of `tx_valid.json` (with Core's maximal- and minimal-flags checks), 84 of 84 script-decided rows of `tx_invalid.json`, and 4,252 of 4,252 checks over all 2,244 entries of `script_assets_test.json`. The build keeps a 22-entry asset sample; the full asset run is manual and was last done on December 2, 2026. The 9 `BADTX` rows of `tx_invalid.json` fail `CheckTransaction`, which is now a rule in the tree (`Consensus/CheckTransaction.lean`). Every Core v28.0 JSON vector file that concerns scripts or signatures runs from the tree ([Tests README](../Tests/README.md#core-vector-files)); the opcode table is compared on all 256 bytes with Core's source (`CoreOpcodeCheck`); three dumps of `feature_taproot.py --dumptests` and seventeen recorded mainnet spends agree; Core's `DoTest` flag-subset re-check is run deterministically (38,624 derived flag sets, none disagree) ([Differential runs](../Tests/README.md#differential-runs-against-bitcoin-core)). In `BtcLean`, `p` and `n` are proved prime and the secp256k1 group law, closure of `add`, the order of the generator and the cofactor fact are proved ([curve proofs](../BtcLean/Crypto/README.md)). The block rule is described under [What landed](#what-landed-in-a5f0872784ad4b). What remains before the complete Core v28.0 script rule can be claimed is tracked in [issue #20](https://github.com/Roasbeef/btclean/issues/20); [issue #5](https://github.com/Roasbeef/btclean/issues/5) tracks the cryptographic boundary as a whole.

Rung 2 is under way. The repository is on Lean 4.34.1 with mathlib v4.34.1, and Perennial (`4b18a8f`) is a Lake dependency; the Go proofs are the non-default library `GoProof`. The fork is `roasbeef/btcd` branch `script-verify-goose` at `4024e569`, based on upstream btcd master at `2c467023`, with `github.com/decred/dcrd/dcrec/secp256k1/v4` replaced by branch `secp256k1-goose` of `Roasbeef/dcrd` at `0331d2c0`. A verdict corpus test records all 6,735 spends of Core's script vectors and the Taproot reference tests against a golden file from untouched v0.26.0. Where writing the contracts showed the library to differ from the specification, the fork follows the specification ([register](../Verification/Btcd/findings.md)). The Go-source statement is `newEngine_execute_any`: for a spend meeting its stated assumptions, the fork's `NewEngine` either returns an error and the Lean `verifyScript` fails the spend, or returns an engine on which `Execute` returns `nil` exactly when `verifyScript` accepts; `newEngine_execute_any_scriptCheck` is the same against `scriptCheck`. It is partial correctness. On this branch it is no longer vacuous, and it is composed with the translated package initialisation (`spendPathInit_newEngine_execute_any_scriptCheck`). [Proof guide](../Verification/Btcd/README.md#the-go-source-statement) · [Engine guide](../Verification/Btcd/Txscript/Engine/README.md) · [Init guide](../Verification/Btcd/Txscript/Init/README.md) · [Decisions D7 to D16](../Verification/Btcd/decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs)

The unchanged-ELF proofs target the RISC-V binary whose digest starts with `58bdb794`. The hash, Go version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md). Those leaves are not on the critical path of the ladder and did not change in this batch; see the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan).

The [register of proof preconditions, assumptions and specification alignments](../Verification/Btcd/findings.md) lists what each Go proof assumes. Add an entry there whenever a proof needs a new precondition or a contract cannot be stated.

## Status on December 5, 2026

### Start here

`784ad4b` and the docs commit on it were pushed to `origin/master` on December 5, 2026 (72 commits over `a5f0872`). Gate history in this range: all six gates (`lake build`, `lake build Tests`, `lake exe module-audit`, `lake test`, `lake lint`, `lake build GoProof`) exited 0 on `945a1f8`; the five Lean gates exited 0 on `ff02aa8`; `lake build GoProof` exited 0 on `7dad74c` and on `8c11702` (4,197 jobs). All six gates then exited 0 on `784ad4b` itself, the last code commit: `lake build`, `lake build Tests`, `lake exe module-audit` (no violations), `lake test` (the mainnet fold connected blocks 1 to 4,032 in about 43 seconds), `lake lint`, and `lake build GoProof` (4,197 jobs).

The full `script_assets_test.json` run last passed at `a5b2f83` (December 2). No commit in this range changes a definition of the spend rule: under `BtcLean/Script/` the range only adds `Spend/Unspendable.lean` and appends `connectBlockScriptsUtxoRule` to `Spend/Block.lean`. So the run was not repeated.

Smallest next pieces, in priority order (detail and exit criteria in [What to do next](#what-to-do-next)):

1. Real blocks through the composed `connectBlock` at the soft-fork heights, starting with the BIP34 boundary and the BIP30 repeat blocks.
2. The full script run of block 481824 (4,441 prevout transactions), with a fetch path that survives the explorer's rate limit.
3. Discharge the hypotheses of `BlockConnects.blockSpentCoins?_eq_core` and close the row-34 difference with a no-repeated-txid statement over history.
4. The owner's decision on retiring the older, weaker premises kept beside the new rules.
5. Go side: derive `ExtraPkgInit`'s three globals from translated initialisers, and restate `SigCacheMethodContract` and `BorrowContract` so the real code can meet them.

Working rules that cost time when missed: `lake build GoProof` takes no `-j` flag; never run `lake update` or `lake exe cache get` in a worktree that should reuse a build cache (clone `.lake` copy-on-write instead); `generate_txscript.py` check mode needs the fork checkout at `4024e569`; concurrent `GoProof` builds on one machine can fail with "Too many open files in system" (a rerun passes); worktrees made with an agent's `isolation: worktree` are cut at `origin/master`, not at the branch tip, so a brief must say to fast-forward first; in zsh a gate list kept in a variable must be run with `eval`, or every gate exits 127 without running.

### What landed in `a5f0872..784ad4b`

**Lean: block acceptance end to end.** `BlockConnects pow params s b` (`Consensus/ConnectBlock.lean`) is the conjunction of every rule Bitcoin Core v28.0 enforces on mainnet when it accepts block `b` onto chain state `s` and connects it, one field per rule group, each an existing rule used unchanged:

- Header (`Consensus/HeaderChain/Rule.lean`, `headerRule`): the link to the parent, proof of work (`Consensus/Pow/`: compact target, `checkProofOfWork`, block and chain work), required bits through Core's `getNextWorkRequired` with the retarget, median time past, and the version rule (`Consensus/Header/`).
- Stateless (`BlockCheck.lean`): `CheckTransaction` for every transaction, size, coinbase position, legacy signature-operation count, weight (`Block/Weight.lean`), the merkle rule with Core's mutation flag (`MerkleChecked`), and the witness commitment rule.
- BIP34 (`coinbaseHeightRule`), absolute lock time with the BIP113 cutoff (`BlockFinality.lean`, coinbase included, `lockTimeCutoff_eq_timeFor`), BIP30 by Core's schedule (`bip30Rule`, with the 91,842 and 91,880 repeat exceptions and the BIP34 skip window), the `CheckTxInputs` checks, the accumulated fee, BIP68 (`sequenceLocksRule`), the connect-time signature-operation cost, the scripts under the flags `ScriptFlagParams.blockScriptFlags` derives from the height and the block hash (exception blocks included), and the coinbase amount against `blockSubsidy`.

The coin-reading conjuncts read Core's running view inside the block: `UtxoSet.blockSpentCoinsCore?` (`BlockCoreView.lean`) threads Core's action `UtxoSet.applyCore`, which never inserts an unspendable output (`Chainstate/Unspendable.lean`), and the successor state is the same fold. Theorems:

- `connectBlock_eq_some_iff`, `connectBlock_eq_none_iff`, `connectBlockVerdict_eq_error_first`: the executable `connectBlock` returns the successor exactly when `BlockConnects` holds, and otherwise names the first rule in its order that fails. Only the verdict is specified; the name can differ from Core's reject string when two rules fail.
- `ValidChain` (`ValidChain.lean`) folds `BlockConnects` from `ChainState.genesis` (the genesis header and an empty coin set, since Core never connects the genesis block); `checkValidChain_iff`, `connectBlocks_eq_some_iff` decide it. `ValidChain.validHeaderChain` gives every header-chain theorem to a valid block chain.
- `PreferredBlockChain` is the generic `Preferred` (`ForkChoice.lean`) with chain work over `ValidChain`; `preferredBlockChain_extend`, `PreferredBlockChain.blockChainWork_eq`, `exists_preferredBlockChain`, `isPreferredBlockChain_iff`.
- `ValidChain.totalValue_mainnet_lt_maxMoney`: after any valid mainnet block chain the coin set is worth at most 2,099,999,997,690,000 satoshis, below `maxMoney`. It rests on `BlockConnects.totalValue_successor_le` and the subsidy total in `BlockSubsidy.lean`.
- `ChainState.filteredOf_successors`: no state reached from genesis holds an unspendable coin. `BlockConnects.spentCoins_spendable`, `BlockConnects.blockSpentCoins?_eq_core` (under two hypotheses, see open items).
- Header chains: `ValidHeaderChain` with `tip_commits`, median time past monotone, `ValidHeaderChain.mainnet_permittedDifficultyTransition`, `chainWork_lt_cons`, `coreChainWork_eq_chainWork_of_lt`; retarget: `PowParams.mainnet_permittedDifficultyTransition_calculateNextWorkRequired`, `mainnet_retarget_bounds`; `mainnetGenesis_hash` is kernel-checked from `CreateGenesisBlock`'s arguments.

The module header of `ConnectBlock.lean` maps all 44 checks Core v28.0 makes on mainnet in `AcceptBlockHeader`, `CheckBlock`, `ContextualCheckBlock`, `ConnectBlock` and chain selection to the field that covers each, or says why none does. Three differences from Core are listed there: row 34 (below), row 9 (`time-too-new` reads the node clock; `futureTimeRule` states it separately), and row 27 (assumevalid; `scripts` always runs).

Evidence: `Tests/MainnetFold.lean`, under `lake test`, folds `connectBlockVerdict` over real mainnet blocks 1 to 4,032 by default (about 45 seconds) and 1 to 14,131 with `BTCLEAN_FULL_MAINNET_FOLD` set (about 5 minutes 20 seconds, measured once), from btcd's pinned `blk_0_to_14131.dat`, with seven mutations at block 170. The soft-fork-era rules are exercised on real blocks one rule at a time, outside a chain state: block 481,824 through the codec, the stateless rule, BIP34 and finality; block 769,436 through the script rule from a UTXO set holding its spent coins (91 inputs: 16 P2PKH, 16 P2SH, 52 P2WPKH, 4 P2WSH, 3 P2TR; four mutations fail), the fee and the coinbase-amount rules. All rules run together only on the synthetic chain of `Tests/ConnectBlock.lean`, which checks one mutation per rule group. Core's `pow_tests` cases (except `GetBlockProofEquivalentTime_test`) and the real retargets at 32,256 and 870,912 are in `Tests/Pow.lean`; headers 156,114 to 156,124 pass the composed header rule with stand-ins below the run (`Tests/HeaderChain.lean`).

The limit to state plainly: the `iff` theorems relate `connectBlock` to `BlockConnects`. Neither is proved equal to Core. `BlockConnects` agrees with Core by transcription, each conjunct cited to the v28.0 source it transcribes, and by the tests above. A review pass over `a5f0872..ff02aa8` checked the compact target, retarget, MTP, BIP34, subsidy, merkle flag, witness commitment, `IsFinalTx`, BIP68, BIP30 schedule, `CheckTxInputs`, sigop cost, script flags and reward against Core and found them faithful; its medium findings (in-block coin-set equivalence was prose only, false for an unspendable recreate; no 21 million statement for `ValidChain`; overclaiming prose; missing rows in the differences list) are fixed in `cb79a2c..784ad4b`.

**Go: the vacuity finding and its fix ([finding 42](../Verification/Btcd/findings.md#42--the-top-level-go-theorems-were-vacuous-their-package-state-was-a-closed-hypothesis)).** Every top-level Go-source theorem at `a5f0872` (`newEngine_execute_any` and its `scriptCheck`, `with` and `Exec.Minimal` forms, `wpValidateInput`, `wpValidateTxInputs`, `wpValidateItemsConcurrent` and the block forms) took `H : ExecHyps GF`, whose field `globals` was a closed entailment `⊢ SpendPathGlobals GF state` of heap points-tos. A closed entailment of owned state is false (evaluate it at the unit resource), so `ExecHyps` had no inhabitant and every theorem assuming it was true for no reason. The same shape was in `SigDeps.globals`, `TapSigDeps.globals`, `SigDepsResidual.globals`, several fields of the crypto hypothesis structures, and about 26 leaf hypotheses. `Init/ClosedOwnership.lean` keeps the refutation checked (`iOwn_closed_false`, `spendPathGlobals_closed_false`).

The fix makes package state a precondition: `Init/PkgFact.lean` registers persistent propositions as Perennial package facts (`isPkgInit`), `Init/ScriptPkgs.lean` names them (`sha256Pkg`, `fips140Pkg`, `ripemd160Pkg`, `chainhashPkg`, `schnorrPkg`, `taprootTweakPkg`, `opcodeTablePkg`, umbrella `scriptPkgs`), and `ExecHyps` lost `state` and `globals`. The top-level theorems now take `S : SpendPathState` and `SpendPathGlobals GF S ∗ ExtraPkgState GF` in their precondition (`Init/SpendPathPkgs.lean`); the node path takes the package fact `spendPkg GF S`. The composition theorems `spendPathInit_newEngine_execute_any_scriptCheck` (`Engine/Loop/ExecWitnessTop.lean`) and `spendPathInit_validateInput` (`Blockchain/ValidateInput.lean`) run `crypto/fips140`'s `enabled` initialiser, then `spendPathInit()`, then the spend path, from `ExtraPkgInit` and the caller facts.

A second vacuity was found in review and fixed: the first composition started from `ExtraPkgState`, which owned `groupOrder`, `TagBIP0340Challenge` and `TagTapTweak` read-only, while `spendPathInit` allocates those variables, so the composed triple could only end in `False`. The two tags moved into `SpendPathGlobals` (`wpChainhashVarsInit` now returns them) and `ExtraPkgInit` shrank to `scriptcrypto.errSchnorrSTooBig`, the zero `s256BytePointsOnce`, `s256BytePointsData` and `sync`'s `isPkgInit`, none of which the composed program allocates (the module header lists every `GlobalAlloc` it performs).

Also landed on the Go side: `SigRep` states no checker link; the 22 signature handler triples take it on the step's queries (`LinkedPre`, `SigRep.StepLink`). `ScalarBaseMultNonConst` is proved (`wpScalarBaseMultNonConst`, `Crypto/Secp/BaseMult.lean`) from the computed byte-point table and Perennial's `sync.Once`, and connected: the ECDSA verifier, the Schnorr verifier and the Taproot tweak call `wpScalarBaseMultNonConst_pkg`, and the field `SecpGroup.scalarBaseMult` is gone ([finding 41](../Verification/Btcd/findings.md#41--the-precomputed-byte-point-table-is-computed-by-translated-code)). On the way, the old `JacRep` was found to make `ScalarBaseMultContract` false at `k = 0` (Go returns `X = Y = 0, Z = 1`); the infinity case is now Go's own test.

What the Go statement still assumes:

- Package state: that Go runs the package initialisers before the spend path and that the generated store functions are those initialisers; and `ExtraPkgInit`'s three globals (`errSchnorrSTooBig`, `s256BytePointsOnce`, `s256BytePointsData`), whose packages' initialisers are not translated. The read-only points-tos of `binary.LittleEndian` and wire's `littleEndian` stay closed; their type has no fields, so the points-to is the pure non-null fact (`littleEndian_global`).
- New contracts from the table proof: `AddNonConstInPlaceContract` (`AddNonConst(r, p2, r)` with the result aliasing the first argument) and `ScalarPutBytesUncheckedContract`.
- The arithmetic and group contracts (`SecpArith`, `SecpSchnorrArith`, `SecpGroup`), the `math/big` helper of the scalar inverse (finding 35), `GenericSha256Executed.block_unfold` (finding 38), `RecordApprovedSpec`, `Sha256Code`, `SigCacheMethodContract`, the free-list contracts (`BorrowContract`, `ReturnContract`).
- Code assumptions: the `FuncUnfold`s (nine added for the base multiplication), `sync.Assumptions`, and the type facts.
- Caller facts, flag conditions and size bounds as before (findings 18 to 30); partial correctness only.

### Where the previous edition is now wrong

- It said everything was on `master` at `aee55b7`. The work since is the 72 commits of `a5f0872..784ad4b`, now pushed.
- It described the Go-source theorems as proved under stated assumptions. On `master` those assumptions include a false one, so the theorems are vacuous there (finding 42). Its list of assumptions ("package initialisation including the opcode tables", `ExecHyps.globals`) named the false hypothesis as if it were an ordinary trusted fact.
- It said the block script rule was tested on block 170 only and that a UTXO fold deriving the coin lists was missing. The fold exists (`UtxoSet.blockSpentCoins?`, `blockSpentCoinsCore?`), the script rule runs on block 769,436 from a UTXO set, and the whole block rule is composed in `connectBlock`.
- Its "smallest next pieces" 2, 3 and 4 are done, and piece 1 is done except for block 481,824's full script run. Piece 5 (error names measured against a v28.0 node) is untouched and still open in issue #22.
- It said `SigRep` states the link on every query; it now states none. It listed `ScalarBaseMultNonConst` inside `SecpGroup`; that field is removed. Issue #23's boxes for these three items are ticked.
- The extension row "Serialized block transition" described future work; the Lean side of it now exists. What remains is the btcd side.
- The gate record at `7fb4c40` is superseded by the gate history above.

### Rulings not to re-litigate

Made by the owner, not to be reopened without new evidence:

- Finding 38: the Go daemon keeps the assembly SHA-256 (no `-tags purego`). The gap between Go's generic block function and the per-architecture one is handled in the binary (ISA) rung. Until then `GenericSha256Executed.block_unfold` is a named assumption.
- Translation obstacles in btcec and dcrd are fixed in the forks, not covered by trusted contracts.
- Issue #18, key-path item: discharge it with an unspendable NUMS internal key, with discrete-log hardness as a named hypothesis. Not started.
- December 5: close the Lean rule to full script plus block validation, difficulty, proof of work and fork choice before other work. A node built on another framework was considered and not pursued.
- December 5: the closed-globals fix lands as its own change after the `SigRep` and table items, with the initialiser composition on top. Done.

Design rulings recorded in the tree, which a reader should not try to undo:

- `BlockConnects` reads Core's running view (`applyCore`) by definition; the tree's uniform action `UtxoSet.apply` and the rules over it are unchanged, and `BlockConnects.blockSpentCoins?_eq_core` relates the two.
- `connectBlockVerdict` specifies the verdict, not Core's reject string.
- `time-too-new` and assumevalid are outside `BlockConnects` because they read node-local state (rows 9 and 27).
- Chain work is unbounded `Nat`; Core's wrapped value equals it below `2 ^ 256`, and no unconditional bound exists (`ValidHeaderChain.length_mul_le_chainWork`), so a statement about Core's wrapped comparison carries the bound as a hypothesis.
- Fork-choice ties are node-local (first seen) and are not modelled.
- Query-list exactness is stated through oracle strategies, not as minimality (`OP_CHECKSIG OP_DROP` asks a query whose answer changes nothing).
- Collision resistance is a consumer hypothesis, never an axiom.

### What is deliberately open

Each item is a filed issue, linked at the end of its bullet (issues #24 to #35, filed December 5, 2026).

Lean, block acceptance:

- **Real blocks at soft-fork heights through the composed rule.** The fold stops at 14,131. Not yet run through `connectBlock` on real data: the BIP34 boundary coinbases 227,930 and 227,931 (`Tests/CoinbaseHeight.lean` checks them as byte strings only), DERSIG (363,725), CHECKLOCKTIMEVERIFY (388,381), CSV/BIP68/BIP113 (419,328), SegWit (481,824), the BIP30 duplicate-coinbase pairs 91,722/91,842 and 91,812/91,880 (`Tests/Bip30.lean` tests the exception with hand-built parameters), and the script-flag exception blocks 170,060 and 692,261 (`Tests/BlockScriptFlags.lean` checks the flag word only). A state at height `h` needs `h` headers; `Tests/HeaderChain.lean` shows the stand-in technique. [Issue #24](https://github.com/Roasbeef/btclean/issues/24).
- **The full script run of block 481,824.** It spends outputs of 4,441 transactions (5,192 inputs); blockstream.info refused with HTTP 429 after about 660 fetches, and CI keeps no fixture cache. Block 769,436 stands in for it today. [Issue #25](https://github.com/Roasbeef/btclean/issues/25).
- **The fold's quadratic cost.** `UtxoSet` is a `Finmap`, whose lookups are linear, so the fold's cost grows with the square of the height; 14,131 blocks take about 5 minutes 20 seconds and stay behind an environment variable. [Issue #26](https://github.com/Roasbeef/btclean/issues/26).
- **`BlockConnects.blockSpentCoins?_eq_core` hypotheses.** It assumes every transaction has at most `2 ^ 32` outputs and that created outpoints are fresh in the tree's running set. The first follows from the weight limit; the second is the same no-repeated-txid fact as row 34. [Issue #27](https://github.com/Roasbeef/btclean/issues/27).
- **Row 34.** Where BIP30 is skipped (on the BIP34 chain, below 1,983,702), a non-coinbase transaction recreating an unspent outpoint with a spendable output makes Core's `AddCoin` throw, while `successor` replaces the coin. It needs a repeated txid (`overwrite_source`, `Bip30.lean`). Closing it needs a no-repeated-txid statement over the history, from BIP34 plus collision resistance as a hypothesis. [Issue #27](https://github.com/Roasbeef/btclean/issues/27).
- **Chain work no-wrap.** Fork-choice statements over Core's wrapped `nChainWork` carry `chainWork < 2 ^ 256` as a hypothesis (a valid chain of `2 ^ 224` headers would wrap). [Issue #28](https://github.com/Roasbeef/btclean/issues/28).
- **Fork-choice ties.** `Preferred` is work only; two chains of equal work are both preferred. [Issue #28](https://github.com/Roasbeef/btclean/issues/28).
- **Other networks.** Only mainnet `PowParams`, `ChainParams` and `ScriptFlagParams` exist; no testnet, testnet4, signet or regtest parameters, and no version-bits state (issue #22 has the flag-selection half). [Issue #29](https://github.com/Roasbeef/btclean/issues/29).
- **`MoneyRange` redundancy.** `Tx.Admissible` and the input checks keep Core's `MoneyRange` checks because they range over arbitrary sets; proving them redundant on reachable states using `ValidChain.totalValue_mainnet_lt_maxMoney` is open (`TxContextual.lean` header says so). [Issue #30](https://github.com/Roasbeef/btclean/issues/30).
- **Retarget in general.** `calculateNextWorkRequired` is proved to pass `permittedDifficultyTransition` on mainnet only; other parameter sets (and the testnet minimum-difficulty branch) are not covered. [Issue #28](https://github.com/Roasbeef/btclean/issues/28).
- **`GetBlockProofEquivalentTime`** is not transcribed (only assumevalid uses it, which is outside `BlockConnects`). [Issue #28](https://github.com/Roasbeef/btclean/issues/28).
- **Older, weaker premises kept beside the new rules.** `Tx.Admissible.creates_do_not_overwrite` (BIP30 with no schedule, non-coinbase only), `Block.merkleCommits` used as a condition where Core's mutation flag (`MerkleChecked`) is stronger (the converse is refuted), the truncating `blockSigOpCostRule` (`zipWith` over a short coin list), `Tx.Admissible`'s lock-time field (non-coinbase only, under a supplied clock, beside `BlockFinality.lean`), the `*UtxoRule` forms over `UtxoSet.blockSpentCoins?` (the tree's set, not Core's), and the duplicates the review listed (five `∃ spentCoins` rules beside `Rule.onCoins`, `Tx.InputsValid` beside `Tx.Admissible`, two sigop cost rules, two ancestor lookups, `TxBody.isFinal` beside `LockTimeSatisfied`). The new rules use some of them (`Bip30`, `BlockInputs`, `BlockReward` read `Tx.Admissible`). Retiring them is the owner's decision. [Issue #31](https://github.com/Roasbeef/btclean/issues/31).

Go side:

- **`ExtraPkgInit`'s three globals** are preconditions because `secp256k1/v4/schnorr` and `secp256k1/v4` package initialisation is not translated. [Issue #32](https://github.com/Roasbeef/btclean/issues/32).
- **`Init/ClosedOwnership.lean` is lemmas, not a build check.** Nothing fails the build if a new closed `⊢` of owned state is added as a hypothesis. [Issue #33](https://github.com/Roasbeef/btclean/issues/33).
- **`SigCacheMethodContract` and `BorrowContract`, pre-existing, cannot be proved of the real code as stated.** `BorrowContract` has precondition `True` but `Borrow` reads the package-level free list; `SigCacheMethodContract` takes no ownership of or invariant on the cache, while the real method can return a cached answer. Both need a resource or invariant in the precondition. [Issue #34](https://github.com/Roasbeef/btclean/issues/34).
- **Mechanical doc-strings.** Some doc-strings under `Verification/` label a declaration instead of stating its claim, against the house rule in `AGENTS.md`. [Issue #35](https://github.com/Roasbeef/btclean/issues/35).
- Carried from issues #10 and #23: the remaining six policy flags as exact statements, `removeSignature`/`calcSignatureHash` side conditions from the loop, the `HashCache` methods, `checkBlockScripts` end to end and its link to the `scripts` conjunct of `BlockConnects`, the segwit deployment facts, the `endo*` constants, termination, finding 36's error-name split.

Waiting on the owner from the previous edition, not re-checked: whether `module-audit` gets a tagged exemption for generated inductives (issue #18); whether to delete the superseded `wip-handoff-*` remote branches (six are still on `origin`, beside `wip-handoff` itself).

### Detail

**Priority order.** (1) Script and consensus in Lean to 100%: the Script claim ([issue #20](https://github.com/Roasbeef/btclean/issues/20), [issue #22](https://github.com/Roasbeef/btclean/issues/22)) and the block-acceptance open items above. (2) The Go proofs ([issue #10](https://github.com/Roasbeef/btclean/issues/10), [issue #23](https://github.com/Roasbeef/btclean/issues/23)). (3) The binary rung ([issue #7](https://github.com/Roasbeef/btclean/issues/7)). (4) The C++ question ([issue #6](https://github.com/Roasbeef/btclean/issues/6)). LeanScript, including the layertree case study and the machine layer ([issue #14](https://github.com/Roasbeef/btclean/issues/14), [issue #18](https://github.com/Roasbeef/btclean/issues/18)), ranks below the first item.

**Go-source statement.** Two top-level forms, both in the [proof guide](../Verification/Btcd/README.md#the-go-source-statement), now taking the package state in their precondition:

- `newEngine_execute_any` (and `_scriptCheck`): exact, with the policy flags off.
- `Exec.Minimal.newEngine_execute_any` (and `_scriptCheck`): for every flag word, `Execute` returns `nil` only when the Lean consensus rule accepts, provided the witness bit comes with the P2SH bit.

The composed forms are `spendPathInit_newEngine_execute_any_scriptCheck` and, on the node path, `spendPathInit_validateInput`. The node path is proved per input, per transaction and for the block flag word (`wpValidateInput`, `wpValidateTxInputs`, `wpBlockScriptFlags`), with accept-only forms for any flag word and for `StandardVerifyFlags`.

**Lean rule.** All 21 verification flags and the sigop counts are in the spend rule. An extended interpreter under `BtcLean/Script/Ext/` adds `OP_CAT`, `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY` and part of `OP_TX`, proved conservative. The per-block flag selection is `ScriptFlagParams.blockScriptFlags`, now derived inside `BlockConnects` from the height and hash rather than supplied. A failed tapscript Schnorr check carries Core's code (`SCHNORR_SIG_SIZE`, `SCHNORR_SIG_HASHTYPE` or `SCHNORR_SIG`); the Go refinement compares the verdict only ([finding 36](../Verification/Btcd/findings.md#36--tapscript-schnorr-failures-the-forks-error-codes-do-not-split-as-cores)).

**LeanScript.** Unchanged in this batch. Its own library with a book under [`LeanScript/docs/`](../LeanScript/docs/README.md).

**Fork.** `roasbeef/btcd` branch `script-verify-goose` at `4024e569` (`FORK` in `Verification/Btcd/generate_txscript.py`), on upstream master `2c467023`, built against `Roasbeef/dcrd` branch `secp256k1-goose` at `0331d2c0`. No fork commit was made in this batch.

**Work in progress files.** The branch `wip-handoff` has `handoff/README.md` with setup notes and unfinished pieces: the free list proof and the `JOINK_2` leaf proof.

## Reading order

1. The [verification ladder](../wiki/verification-ladder.md) gives the overall plan and what each rung trusts. The [consensus verification roadmap](../reports/Bitcoin%20consensus%20verification%20roadmap.md) explains the shared Lean rule, the role of Goose and the separate obligations for each binary and architecture.
2. [`BtcLean/Consensus/README.md`](../BtcLean/Consensus/README.md#connecting-a-block), section "Connecting a block", and the header of `BtcLean/Consensus/ConnectBlock.lean` (the 44-row coverage table) give the block rule.
3. [Finding 42](../Verification/Btcd/findings.md#42--the-top-level-go-theorems-were-vacuous-their-package-state-was-a-closed-hypothesis) and the header of `Verification/Btcd/Txscript/Init/SpendPathPkgs.lean` give the Go statement's package state.
4. The [Script VM wiki](../Verification/Btcd/ScriptVM/README.md) follows one spend from the intended interface down to the handler and tokenizer proofs.
5. The [decision register](../Verification/Btcd/decisions.md) gives the reasons behind the current scope. The [lab notebook](../Verification/Btcd/log.md) contains the dated experiments and counterexamples.

## Where the proof stands

| Area | Latest evidence | What the caller still owes |
| --- | --- | --- |
| Script numbers and hashes | Script numbers, SHA-1, RIPEMD-160 and HASH160 are defined and checked against vectors. [Script numbers](../BtcLean/Script/README.md#script-numbers) · [Hashes](../BtcLean/Crypto/README.md#sha-1-ripemd-160-and-hash160) | Nothing further for the rule. |
| secp256k1, BIP340 and ECDSA | Curve, key parsing, BIP340 verification and ECDSA with strict and lax DER are defined; all 19 official BIP340 vectors and 66 Wycheproof rows pass. Group law, closure, primality and the cofactor fact are proved. [Curve spec](../BtcLean/Crypto/README.md#btcleansecp256k1) | Correctness of verification against signing is not proved ([issue #5](https://github.com/Roasbeef/btclean/issues/5)). |
| Sighashes and Taproot | Legacy, BIP143 and BIP341/342 messages and the script-path commitment agree with Core's `sighash.json`, the BIP143 examples and the BIP341 wallet vectors. [Sighashes](../BtcLean/Script/README.md#legacy-and-segwit-v0-signature-hashes) · [Taproot](../BtcLean/Script/README.md#taproot-signature-message-and-script-path-commitment) | Nothing for the rule. |
| Interpreter, spend modes and `ScriptCheck` | Against Core v28.0: 1,207 of 1,207 `script_tests.json` rows, 120 of 120 `tx_valid.json`, 84 of 84 script-decided `tx_invalid.json`, 4,252 of 4,252 checks over `script_assets_test.json`. Query congruence and strategy exactness proved. [Spend modes](../BtcLean/Script/README.md#spend-modes-and-the-scriptcheck-value) | Close the residuals in [issue #20](https://github.com/Roasbeef/btclean/issues/20) and the evidence in [issue #22](https://github.com/Roasbeef/btclean/issues/22). |
| Header chain, proof of work, fork choice | `ValidHeaderChain`, `headerRule`, `getNextWorkRequired`, `mainnet_permittedDifficultyTransition`, `Preferred`; Core's `pow_tests`, real retargets at 32,256 and 870,912, headers 156,114 to 156,124. [Pow](../BtcLean/Consensus/Pow/README.md) · [Header chain](../BtcLean/Consensus/HeaderChain/README.md) | Chain-work no-wrap stays a hypothesis; ties; other networks; retarget beyond mainnet; `GetBlockProofEquivalentTime`. |
| Block acceptance | `BlockConnects`, `connectBlock_eq_some_iff`, `ValidChain`, `PreferredBlockChain`, `ValidChain.totalValue_mainnet_lt_maxMoney`; mainnet fold 1 to 4,032 (14,131 optional), blocks 481,824 and 769,436 per rule, synthetic chain for every rule together. [Connecting a block](../BtcLean/Consensus/README.md#connecting-a-block) | Agreement with Core is by transcription plus tests. Real blocks at soft-fork heights through the composed rule; block 481,824's scripts; row 34; the two hypotheses of `blockSpentCoins?_eq_core`; retirement of the older premises. |
| Go source triples | Handlers, dispatch, loop, `NewEngine`, `verifyWitnessProgram`, sighashes, crypto leaves, SHA-256, the table and `ScalarBaseMultNonConst`; `newEngine_execute_any` and the composed `spendPathInit_newEngine_execute_any_scriptCheck`, non-vacuous since `0c8ba53` (vacuous at `a5f0872`, finding 42). [Go proofs](../Verification/Btcd/README.md) · [Init](../Verification/Btcd/Txscript/Init/README.md) | `ExtraPkgInit`'s three globals; that Go runs initialisers first; arithmetic and group contracts with `addNonConstInPlace` and `scalarPutBytesUnchecked`; `SigCacheMethodContract` and `BorrowContract` restated; finding 38; termination; the items of [issue #10](https://github.com/Roasbeef/btclean/issues/10). |
| Absolute finality | Goose/Perennial checks the translated Go helper; Lean checks finite return of the optimized RISC-V function. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcLean/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| RISC-V leaves (token framing, success scan, one-byte tokens, code separator) | Unchanged in this batch; see the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md). | As recorded there; not on the critical path. |
| Full spend check | `scriptCheck` agrees with Core's vectors; `newEngine_execute_any_scriptCheck` states, under the assumptions above, that the fork returns the same verdict. No theorem says a binary does. | Discharge the Go-side assumptions, then prove the binaries. |

## What to do next

The order follows the priority list: Script and consensus in Lean first, then the Go proofs, then the ISA rung, then C++.

1. **Real blocks at soft-fork heights through `connectBlock`.** Build chain states at the listed heights with real headers for the window the rules read (median time past, retarget period, the BIP34 ancestor) and stand-ins below, plus the coins each block spends, fetched by txid and checked to hash to the outpoint's txid. Exit: `lake test` connects real blocks 227,930 and 227,931, 363,725, 388,381, 419,328, 481,824, the BIP30 blocks 91,722, 91,812, 91,842 and 91,880 under mainnet parameters (the last two through the repeat exception), and the two script-flag exception blocks, each with one mutation that fails with the expected rule name.
2. **Block 481,824's full script run.** Choose a fetch path that does not depend on one explorer's rate limit (a pinned prevout bundle authenticated by txid, or a local node), and measure the runtime. Exit: all 5,192 inputs pass `connectBlockScriptsUtxoRule` under `lake test` or a documented manual run, with a mutation that fails.
3. **No repeated txid over history.** State that on a valid mainnet chain no transaction creates an outpoint already unspent, from BIP34 coinbase heights and collision resistance as a hypothesis. Exit: a theorem that discharges the freshness hypothesis of `BlockConnects.blockSpentCoins?_eq_core` (and the `2 ^ 32` output bound, from the weight limit), and row 34 removed from the differences list or restated as conditional on a named collision hypothesis.
4. **Retire or keep the older premises.** Present the list in "What is deliberately open" to the owner with use counts. Exit: an owner decision recorded, and for each item either a removal commit with its users moved to the new rule or a module-header note saying why it stays.
5. **Fold cost.** Run the fold over a packed or hashed coin set proved equal to the `Finmap` specification (the `Impl/` transport pattern). Exit: the 14,131-block fold runs under `lake test` by default in under a minute.
6. **Smaller Lean items.** `MoneyRange` redundancy on reachable states; `calculateNextWorkRequired` against `permittedDifficultyTransition` for any parameters; testnet, testnet4, signet and regtest parameters; `GetBlockProofEquivalentTime`. Each exit is the named theorem or parameter set with its Core test vectors.
7. **Script claim residuals** ([issue #20](https://github.com/Roasbeef/btclean/issues/20), [issue #22](https://github.com/Roasbeef/btclean/issues/22)): measure with a v28.0 node the error names that today come from reading `interpreter.cpp`; the remaining mainnet evidence items. Rerun the full asset run whenever the spend rule changes.
8. **Go proofs** ([issue #10](https://github.com/Roasbeef/btclean/issues/10), [issue #23](https://github.com/Roasbeef/btclean/issues/23)):
   - Derive `ExtraPkgInit`'s globals by translating the initialisers of `secp256k1/v4/schnorr` and `secp256k1/v4` (or a generator-written store function for them, as for chainhash). Exit: the composition theorems start from `True` plus caller facts and `sync`'s package fact.
   - Restate `SigCacheMethodContract` and `BorrowContract` with the resources the real code reads, and prove them or record why not. Exit: neither is satisfiable only by code other than the fork's.
   - Make the closed-ownership guard a check: a test or audit that fails when a public hypothesis is a closed entailment of owned state. Exit: adding `(h : ⊢ iOwn γ v)` to a theorem fails `lake build GoProof` or `lake exe module-audit`.
   - Link `checkBlockScripts` to the `scripts` conjunct of `BlockConnects`. Then the remaining #10 items: the six policy flags, the loop-side conditions of `removeSignature` and `calcSignatureHash`, the `HashCache` methods, deployment facts, termination.
   - Rewrite the mechanical doc-strings under `Verification/` so each states its claim.
9. **The binary rung** ([issue #7](https://github.com/Roasbeef/btclean/issues/7)), including finding 38's per-architecture SHA-256.
10. **The C++ question:** whether to evaluate LLVM IR as a shared layer, or to prove Core's binary directly ([issue #6](https://github.com/Roasbeef/btclean/issues/6)).
11. **LeanScript**, ranked below the first item: [issue #18](https://github.com/Roasbeef/btclean/issues/18), [issue #16](https://github.com/Roasbeef/btclean/issues/16), [issue #15](https://github.com/Roasbeef/btclean/issues/15), [issue #14](https://github.com/Roasbeef/btclean/issues/14), [issue #19](https://github.com/Roasbeef/btclean/issues/19); and the unfinished pieces on `wip-handoff` (the free list and `JOINK_2`).

## Decisions and extensions

The [decision register](../Verification/Btcd/decisions.md) records the rationale,
the consequences for subsequent proofs, and evidence that would justify revisiting
a choice. Keep old entries when a choice changes and link to its successor.
The [two-track Script spend issue](https://github.com/Roasbeef/btclean/issues/4)
(closed; superseded by the [ladder](../wiki/verification-ladder.md)) tracked
the independent Lean verdict and the proofs about btcd. The
[Loom pilot](https://github.com/Roasbeef/btclean/issues/3) (closed) measured
parallel proof packets before increasing concurrency.

| Extension | Relationship to the current goal | Evidence needed to pursue it |
| --- | --- | --- |
| Reusable Go verification tooling | The Go contract and linked proof skills already run in this fork. | A second real Go target should identify the reusable semantic or tooling requirement and replay it independently of Bitcoin. |
| ARM64, x86-64 and Bitcoin Core binaries | Each implementation/ISA pair has its own compiled code and ABI. The Lean consensus rule can be shared. Core is proved directly against the Lean rule, without a C++ source logic. | Pin each additional executable and prove its actual reachable instructions and frame against the same rule. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Ladder](../wiki/verification-ladder.md) |
| LLVM IR as a shared layer | Clang and TinyGo output could share one proof layer between Core and an allocation-free btcd kernel. | An evaluation of what the IR semantics would cost and trust, compared with proving binaries directly. [Issue #6](https://github.com/Roasbeef/btclean/issues/6) |
| Verified cryptography behind the boundary | The fork's Go proof assumes a small set of arithmetic and group functions meet their contracts. | A verified or checked implementation for each function, or a proof of the Go one against the curve specification. [Issue #5](https://github.com/Roasbeef/btclean/issues/5) |
| RISC-V binary framework | Replaces hand-stepped traces with a model, symbolic execution, a frame rule, function contracts, a loop rule and layout-independent statements. | A reduction in Lean lines per instruction on a real path, and one claim that survives a rebuild. [Issue #7](https://github.com/Roasbeef/btclean/issues/7) · [Ladder](../wiki/verification-ladder.md#the-binary-framework) |
| btcd block connection | The Lean side (`BlockConnects`, `connectBlock`, `ValidChain`) now exists. The Go side proves the per-input and per-transaction script checks only. | Prove btcd's block connection, starting with `checkBlockScripts`, against `BlockConnects`. |
| Upstream proof leaves | The roadmap inventories upstream candidate PRs, including the two BIP68 leaves. | Refresh each PR against the fork's base and rerun its build before using its declarations. [Recorded candidates](../reports/Bitcoin%20consensus%20verification%20roadmap.md#follow-finality-into-block-validation) |
| Static btcd verifier pilot | The fork's static OP_SUCCESS table and refactors 4 to 10 are committed; no rebuilt ELF has been authenticated or measured yet. | Prove the table agrees for all 256 bytes, rebuild and authenticate the new ELF, and compare reachable runtime calls. [Pilot issue](https://github.com/Roasbeef/btclean/issues/2) · [Artifact rule](../Verification/Btcd/decisions.md#d2--share-the-bitcoin-rule-and-verify-each-executable) |

## How to verify and update

Run from the repository root. The artifact replay rebuilds the executable and
authenticates code and data. The project gates check Lean and the fetched
block fixtures. `lake build GoProof` builds the Go proofs; the first build
compiles Perennial from source, about ten minutes on four cores, and the
default `lake build` builds none of it. The Unicorn commands and negative controls are in the
[VM replay guide](../Verification/Btcd/ScriptVM/README.md).

```sh
go -C Verification/Btcd/RiscV run ./replay
lake build
lake build Tests
lake exe module-audit
lake test
lake lint
lake build GoProof
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./negative "$elf"
GOWORK=off go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly .
```

`lake test` folds `connectBlock` over mainnet blocks 1 to 4,032. To fold
all 14,131 blocks of the fixture (about five minutes):

```sh
BTCLEAN_FULL_MAINNET_FOLD=1 lake test
```

The build keeps a 22-entry sample of `script_assets_test.json`. The full run
over all 2,244 entries is manual; the sharded script takes about half an hour on 16 cores (single-threaded, about an hour and a half):

```sh
Tests/ScriptSpend/full-run.sh 12
```

The full `lake lint` runs out of memory on a 15 GB machine; run it module
by module there ([issue #9](https://github.com/Roasbeef/btclean/issues/9)).

At each proof milestone update the affected row, its baseline, evidence and next
acceptance check. Add dated measurements and counterexamples to the
[lab notebook](../Verification/Btcd/log.md). Keep the implementation map and
replay details in the [proof wiki](../Verification/Btcd/ScriptVM/README.md).
This handoff follows Loom's convention of recording the baseline for each
changed area and linking to its evidence. [Loom handoff at the inspected revision](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md)
