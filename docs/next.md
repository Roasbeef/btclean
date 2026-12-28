# Current handoff

[Code tour](code-tour.md) · [Wiki index](../wiki/) · [Verification ladder](../wiki/verification-ladder.md) · [ISA models](../wiki/isa-models.md) · [ARM64 design note](arm64.md)

## Start here (December 28, 2026, UTC)

The merged work is on `wip/project-thread-8lwdzw`. There is no pull request and
`master` is unchanged. All checks listed under "What ran" passed on the last
merged round (`ce5ee6c82`). No person has reviewed the proofs.

The merged branch pins btcd `4024e569`. A switch to btcd `45552f56` is in
progress on a separate branch and is **not** merged.

### What is proved, by binary

Script and spend checking (all spend types: P2PK, P2PKH, multisig, P2SH,
segwit v0, Taproot and later witness versions) agrees with `scriptCheck` on all
four binaries. The December 26 section below has the theorems and their limits.
One update: on RV64, Core's spend theorems now run the linked secp256k1 public
key, signature and x-only key parsers (`served_parsed`, `exists_parsed`), so
those are no longer contracts there.

Block validation is partly proved. [block-validation.md](block-validation.md)
has one row for each proved function, with its theorem.

| Binary | Merged | Not merged or not proved |
| --- | --- | --- |
| Core RV64 | Difficulty and work, header checks and acceptance, `CheckBlock` and contextual checks, chain selection, the coin cache, `ActivateBestChainStep`, `DisconnectTip`, `ConnectTip`, `ReceivedBlockTransactions`, block parsing, the transaction loop of `ConnectBlock` | All of `ConnectBlock`, `ActivateBestChain` |
| Core x86-64 | Difficulty and work, header checks and acceptance, `CheckBlock` and contextual checks, chain selection, `ActivateBestChainStep` | Coin cache, `ConnectTip`, `DisconnectTip`, `ConnectBlock`, parsing |
| btcd RV64 | Header checks and header choice, block sanity and context, soft fork states, block parsing | Block connection is partly merged (`ConnectTip` and the coin cache work are in); the rest is on branches |
| btcd x86-64 | Header checks and header choice, block sanity and context, soft fork states (given `thresholdStateTransition`) | Block connection, parsing |

"Given the functions that it calls" in the table of block-validation.md means
that those callees are assumptions of the theorem.

### Assumptions and limits

* The models of RV64 and x86-64 are ours. They were compared with other models
  only on parts of the code (see "Trust boundary" below). Nothing shows that
  real hardware or a whole node behaves as the model.
* Each theorem speaks about the pinned binaries only.
* The Go runtime, the C and C++ libraries, the allocator, locks, disk and log
  functions and most of secp256k1 are contracts. So is each callee that a
  theorem names as given.
* A theorem with contracts says nothing if they cannot hold together. For Core,
  `Chain/CoreModel` gives concrete memories for some functions, not for all.
  [Issue 74](https://github.com/Roasbeef/btclean/issues/74) is one gap.
* Core theorems assume that writes to disk succeed. `FindMostWorkChain` assumes
  that the blocks of all candidates are stored (no pruned node).

Open issues for this work: [72](https://github.com/Roasbeef/btclean/issues/72),
[73](https://github.com/Roasbeef/btclean/issues/73),
[74](https://github.com/Roasbeef/btclean/issues/74),
[75](https://github.com/Roasbeef/btclean/issues/75),
[76](https://github.com/Roasbeef/btclean/issues/76).

### Open branches

Work is paused and these are the tips at the pause (December 28, 2026, UTC).
Each branch is pushed and has a `HANDOFF.md` at its root: read it first. "New
pin" branches contain the pin switch, so merge the switch first.

<!-- branches -->
| Branch | Tip | btcd pin | What it holds | State |
| --- | --- | --- | --- | --- |
| `wip/project-thread-3gtg43` | `e923949b6` | old | Core RV64: `InvalidChainFound` is proved; `ActivateBestChain` is half done, in files that are not imported. | `lake build` passes. |
| `wip/project-thread-7kki5w` | `beb6f4fcc` | old | Core x86-64: `DisconnectTip` and `ConnectTip`. | Its x86-64 modules build. No full build. |
| `wip/project-thread-bb2339` | `bedebc93f` | new | btcd RV64: headers, chain selection and block processing. | Does not build as a whole. |
| `wip/project-thread-ef8yb3` | `4a43a696b` | new | **The btcd pin switch.** Base of all new-pin branches. | Not green: see below. |
| `wip/project-thread-gk1mvi` | `1cd33d76a` | old | Linked secp256k1 code: the modular inverse, in part (the parsers are merged). | Full build and axiom audit pass. |
| `wip/project-thread-gnyzzs` | `d4cc80199` | old | btcd x86-64: the transaction and block reader. | Paused at a clean point. No build of all modules together. |
| `wip/project-thread-hyi53f` | `2bc4c00ae` | new | btcd x86-64: block connection, `checkConnectBlock` half done. | Does not build as a whole; one unfinished file has `sorry`. |
| `wip/project-thread-l02pll` | `883a79f96` | old | Core x86-64: the Init proof (`preparesData`), with part of `xp9lxd`. | Merged tree not built as a whole; theorem not in the audits. |
| `wip/project-thread-nfyirm` | `6d9bb2a36` | old | Core RV64: `CheckInputScripts` is proved and joined into `ConnectBlock`. | See its `HANDOFF.md` for the last build check. |
| `wip/project-thread-r1lk21` | `bffa0885e` | new | btcd block structure checks and soft fork states; `checkBlockContext` proved on both processors. | Merge the tip. No full build. |
| `wip/project-thread-rx6vlg` | `636fa9585` | new | btcd RV64: block connection. | Does not build as a whole. |
| `wip/project-thread-xp9lxd` | `bec7a469c` | old | Core x86-64: block connection, `DisconnectBlock` half done. | Its x86-64 modules build. No full build. |
<!-- /branches -->

### The btcd pin switch

`wip/project-thread-ef8yb3` moves the images, data rows, extractor constants
and Goose headers to btcd `45552f56` (Go 1.26.12) and translates the addresses
of functions that only moved. Functions whose code really changed need new
proofs. The switch is **not green**: the last full build was stopped at 10,645
of 19,073 jobs with 20 failing modules, listed in that branch's `HANDOFF.md`,
and more will appear. No audit has run on the new pin. Other new-pin branches
repair some of these modules, but they were never combined.

To continue: merge `ef8yb3`, then the new-pin branches one at a time, then
translate the old-pin branches with `scripts/repin/` on that branch. Never edit
addresses by hand, and translate only once. Keep the merged branch on the old
pin until the full build and all checks pass on one tree.

### Still to do on the history

The pushed work branches need one rewrite so that every commit has the
repository owner as author and committer and no AI attribution lines. Commits by
other people keep their authorship. `master` is left alone unless the owner says
otherwise. The commit ids in this file will change with the rewrite.

### How to build and check

Use Lean 4.34.1 and the committed manifest. On a new checkout run
`lake exe cache get` first. Use one Lake build per directory.

```sh
lake build BtcLean Tests ModuleAudit LeanScript KernelTests Fuzz
lake exe module-audit            # batched; peak memory about 2.6 GB
lake exe runLinter BtcLean
lake exe runLinter Tests
```

The build output takes about 28 GB, more than the 14 GB of disk that GitHub
documents for its standard runners, so CI may not fit. This was not tried.
The replays, path audit and negative controls are described in
[Verification/ISA](../Verification/ISA/README.md#reproduce-the-inputs) and under
"Replay" below. A build alone does not replace them.

## ISA handoff, December 26, 2026 (UTC)

**btcd agrees with Script for every kind of spend, on RV64 and on x86-64.**
This covers P2PK, P2PKH, bare multisig, P2SH, P2WPKH, P2WSH, both of these
inside P2SH, the Taproot key path, the Taproot script path and witness programs
of later versions. The scripts can
be any scripts. The theorems speak about the whole caller: it calls NewEngine
and then Execute, and it sees two nil errors exactly if
`BtcLean.Script.scriptCheck` accepts. The limits are listed below.

**Bitcoin Core agrees with Script on both architectures for every kind of
spend, Taproot included.** VerifyScript returns the judgment of `scriptCheck`
and stores the code of the reference error.

| Binary | Theorem | Limits |
| --- | --- | --- |
| btcd RV64 | [`EngineCaller.agrees_hashing`](../BtcLean/Impl/ISA/RV64/EngineLateAgrees.lean) | Scripts that parse, have at most 10,000 bytes and are not both empty. The other spends have [their](../BtcLean/Impl/ISA/RV64/EngineRefusesLong.lean) [own](../BtcLean/Impl/ISA/RV64/EngineRefusesParse.lean) [theorems](../BtcLean/Impl/ISA/RV64/EngineResult.lean). |
| btcd x86-64 | [`EngineCaller.agrees`, `EngineCaller.agreesBy`, `ScriptCaller.agrees`](../BtcLean/Impl/ISA/X86/EngineAgrees.lean) | `ScriptCaller.agrees` covers all pairs of scripts, also the ones that do not parse. `EngineCaller.agreesBy` allows a signature cache. |
| Core RV64 | [`agree_every`](../BtcLean/Impl/ISA/RV64/CoreEverySpendVerify.lean) | WITNESS implies P2SH. At most 4,000,000 witness items of at most 4,000,000 bytes each, which [every witness in a block](../BtcLean/Impl/ISA/Spend/WitnessWeight.lean) meets. |
| Core x86-64 | [`agree_every`](../BtcLean/Impl/ISA/X86/EverySpendVerify.lean) | The same. |

Further limits on btcd:

* WITNESS comes with P2SH, and no policy flag is set.
* If the witness has more than 1,000 items, then the runtime must be able to
  move the table of the main stack, and the heap must have room for it. The
  items and the signature budget stay below 2^31.
* If the caller passes cached transaction hashes, then for version 0 they are
  the hashes of the transaction. btcd passes nil if no input of the transaction
  has a witness. NewEngine then computes the hashes itself, from the source of
  the spent outputs. The theorems in the table cover both callers. For a Taproot
  spend with a witness and a caller that passes nil, the signed input must not
  have the null outpoint, which only a coinbase input has. On RV64
  [`EngineCaller.agrees`](../BtcLean/Impl/ISA/RV64/EngineSpendAgrees.lean) says
  more for a caller that passes the hashes: one library of answers is enough for
  the whole run of NewEngine.
* For a Taproot output the caller passes a source of the spent outputs. A nil
  source is allowed for every other output.
* On RV64 the engine may hold a signature cache from `NewSigCache`. The code of
  its two methods runs, and the lock, the Go map and the atomic addition are
  contracts. The [concrete memory](../BtcLean/Impl/ISA/RV64/ModelKeeper.lean) may
  hold such a cache.
* On x86-64 the caller may pass a signature cache. `EngineCaller.agreesBy`
  holds for every cache that the ECDSA check and the BIP340 check allow, for
  every kind of spend and both kinds of caller. A cache that is nil, or that
  finds only checks that pass, is allowed
  ([`HeldWith`](../BtcLean/Impl/ISA/X86/SigCacheBare.lean),
  [`TapCache.held`](../BtcLean/Impl/ISA/X86/SigCacheTapHeld.lean)). A cache
  from NewSigCache is one:
  [`EngineCaller.agreesMade`](../BtcLean/Impl/ISA/X86/SigCacheMadeAgrees.lean)
  takes it, because Exists and Add run from their linked code
  ([`Exists.run`](../BtcLean/Impl/ISA/X86/SigCacheExistsRun.lean),
  [`Add.run`](../BtcLean/Impl/ISA/X86/SigCacheAddRun.lean)). Only the lock, the
  map, the comparison of bytes and the atomic addition of the Go runtime
  remain as contracts. `agrees` is the case without a cache. The x86-64
  example passes a real cache from NewSigCache in R9, in a gap behind its
  arena, and the example runtime serves the lock, the map and the atomic
  additions
  ([`engine_agrees_cached`](../BtcLean/Impl/ISA/X86/ModelKeeperAgrees.lean),
  [`engine_agrees_late_cached`](../BtcLean/Impl/ISA/X86/ModelKeeperLate.lean)).
* The Go runtime and the secp256k1 package are contracts. The proofs do not run
  their code. On x86-64 the hash functions are contracts too. On RV64
  [`hashing_code`](../BtcLean/Impl/ISA/RV64/ModelImplemented.lean) runs SHA-256,
  SHA-1, RIPEMD-160 and
  [Hash160](../BtcLean/Impl/ISA/RV64/GoHash160/Hash.lean) from the linked code.
  On both machines the proofs do run the functions that btcd uses to build its
  messages: `newTxSigHashes`, the methods of `bytes.Buffer`, the writers in
  `wire`, `TaggedHash` and `HashB`.

Further limits on Core:

* The caller passes the BIP143 hashes if a version 0 program runs, and the
  BIP341 hashes for a Taproot output. Both are needed only if the witness of the
  input is not empty. Core prepares them in these cases.
* The checker is `TransactionSignatureChecker` or its subclass with a signature
  cache, which bitcoind uses to validate blocks. `agree_every` runs the code of
  the subclass and of the hash that names an entry. `agree_every_linked` also
  runs the code of the cache: the lookup, the storing of new entries, the moves
  of old entries and the ageing. One thread runs. The lock functions of the C
  library are contracts, and so are the two atomic operations of libatomic on
  RV64. The table has fewer than 2^31 entries.
* The local static variables of EvalScript and VerifyScript are initialised.
* The allocator, the C++ exception runtime and secp256k1 are contracts. On
  x86-64 the hash functions are contracts too. On RV64
  [`served_hashed`](../BtcLean/Impl/ISA/RV64/CoreEverySpendHashed.lean) proves
  them from the linked code. The allocator can serve about 403 requests for
  each byte of the scripts and of the longest witness item, and more for a
  large witness.

**A signature cache in Core does not change the verdict.** `agree_every` gives
the verdict for the entries that the cache holds, whatever they are.
`agree_every_honest` ([RV64](../BtcLean/Impl/ISA/RV64/CoreEverySpendHonest.lean),
[x86-64](../BtcLean/Impl/ISA/X86/EverySpendHonest.lean)) concludes that the
verdict is the one of `scriptCheck` for a cache whose entries come from valid
signatures. A given log lists the hashed inputs of these signatures. The one
condition is that no signature check of this spend has the digest of another
input in the log, or the digest zero, which marks an unused place.

`agree_every_linked`
([RV64](../BtcLean/Impl/ISA/RV64/CoreEverySpendLinked.lean),
[x86-64](../BtcLean/Impl/ISA/X86/EverySpendLinked.lean)) assumes nothing about
the lookup. The cache is the real object with its table in memory, and the
checker may store new entries or not. If every entry of the table comes from a
valid signature in the log, VerifyScript returns the verdict of `scriptCheck`.
At the end every entry still comes from a valid signature, in the log or in
this run, so the next spend can start from there. The condition about digests is
the one above, with the signatures of this run added to the log. A new cache has
an empty table and meets the condition about the entries.

**One concrete state meets all premises for btcd.** This rules out a
contradiction between them. For RV64 see
[`every_spend`](../BtcLean/Impl/ISA/RV64/ModelVerdict.lean), which includes
Taproot with any witness that fits in a block, and
[`hashing_spend`](../BtcLean/Impl/ISA/RV64/ModelLateVerdict.lean) for a caller
that passes the hashes or nil. In
[`hashing_code`](../BtcLean/Impl/ISA/RV64/ModelImplemented.lean) the same run
passes through the linked hash functions. For x86-64 see
[`engine_agrees_example`](../BtcLean/Impl/ISA/X86/ModelEngineAgrees.lean) and
[`engine_agrees_late`](../BtcLean/Impl/ISA/X86/ModelEngineLate.lean), the second
for a transaction with one input and no cached hashes.
For Core's `agree_every` see `exists_every` on
[RV64](../BtcLean/Impl/ISA/RV64/CoreEverySpendLoaded.lean) and on
[x86-64](../BtcLean/Impl/ISA/X86/EverySpendLoaded.lean). Both cover every spend
in a block within the weight limit if no script has more than 10,000 bytes
([LoadedBlock](../BtcLean/Impl/ISA/Core/LoadedBlock.lean)).
`exists_every_cached` in the same files does this for a checker with any
signature cache. For `agree_every_linked` see `exists_every_linked` and
`exists_every_fresh` on
[RV64](../BtcLean/Impl/ISA/RV64/CoreEverySpendLinkedLoaded.lean) and on
[x86-64](../BtcLean/Impl/ISA/X86/EverySpendLinkedLoaded.lean). The table has
524,288 entries, which take 16 MiB. The condition about digests remains a
premise there, because it is a property of SHA-256.

**One theorem joins all four binaries.**
[`judge_every_four`](../BtcLean/Impl/ISA/Spend/EveryFour.lean) takes one input
of a transaction in a block within the weight limit, and one set of flags. Each
binary has a concrete memory with its linked code and this spend, and all four
give the verdict of `scriptCheck` there. No condition on a machine state
remains. There is one coin for each input, no amount is negative, and each spent
script has at most 10,000 bytes. Both nodes drop an output with a longer script,
so it is never a coin. The script of the input can have any size.
`accept_every_four` in the same file needs no limit on a spent script: if
`scriptCheck` accepts all inputs of the transaction, then all four binaries
accept each of them. `agree_every_four` states the result for one spend, with
the bounds of [`SpendInRange`](../BtcLean/Impl/ISA/Spend/SpendInRange.lean).

[`validate_every_four`](../BtcLean/Impl/ISA/Spend/EveryCaller.lean) says the
same for the caller in btcd's block validation, which passes nil instead of the
cached hashes for a transaction without witness data. No two inputs may spend
the same outpoint, which is a consensus rule.
[`judge_every_cached`](../BtcLean/Impl/ISA/Spend/EveryCached.lean) also takes
the caller in Core's block validation, with the code of Core's signature cache
on a table with entries from valid signatures. Its premise about digests is the
one of `agree_every_linked`.

The Go runtime, Core's storage functions and secp256k1 are concrete libraries
that follow their contracts. On RV64 the runs pass through the linked hash
functions. On x86-64 the hash functions are such a library too.

**No person has reviewed these proofs yet.** The pull requests 67 to 70 show as
merged only because a push to their base branch contained their commits.

### Next steps

1. The rest of block validation. The [map](block-validation.md) lists each
   function with its rule and describes the tactics.

## ISA proofs up to December 24, 2026 (UTC)

The theorems below cover single families of spends. The section above has the
general theorems. The narrower ones remain useful, because some give more than
the verdict, for example the stored error or the joint statement for all four
binaries.

**The P2SH theorems for btcd on RV64 were vacuous and are repaired.** Two
conditions of [`World`](../BtcLean/Impl/ISA/RV64/ExecuteWorld.lean)
contradicted each other: the live stack slots of the constructor counted as
fixed inputs, and the fixed inputs had to miss the stack area. The slots are
now separate from the inputs. To rule out another contradiction, one concrete
memory, stack, Go runtime and cryptographic library meets all assumptions at
once:

* [`Example.entry`](../BtcLean/Impl/ISA/RV64/SpendAgree.lean) for P2SH, for
  every unlocking script of data pushes, every 20-byte hash and all flags with
  P2SH and without WITNESS. `Example.runs` is the agreement with Script for
  P2SH around P2PKH in this state, with no assumption about the machine.
* [`Example.keyEntry`](../BtcLean/Impl/ISA/RV64/SpendKey.lean) for P2PK, for
  every key script and all flags where WITNESS implies P2SH. `Example.runs_key`
  is the agreement.
* [`Example.programEntry`](../BtcLean/Impl/ISA/RV64/SpendSegwitState.lean) for
  every witness program of version zero with 2 to 40 bytes, one to three
  witness items of at most 520 bytes and all flags with P2SH and WITNESS.
  [`Example.runs_program`](../BtcLean/Impl/ISA/RV64/SpendProgramRun.lean) is
  the agreement for P2WPKH, and
  [`Example.runs_scriptHash`](../BtcLean/Impl/ISA/RV64/SpendScriptRun.lean) the
  one for P2WSH around P2PKH, for a program that is a true stack item.
* [`Example.programFetched`](../BtcLean/Impl/ISA/RV64/SpendProgramFetched.lean)
  for the same programs when the caller passes a fetcher, for every amount.
  [`Example.runs_programFetched`](../BtcLean/Impl/ISA/RV64/SpendProgramFetchedRun.lean)
  and
  [`Example.runs_scriptFetched`](../BtcLean/Impl/ISA/RV64/SpendScriptFetchedRun.lean)
  are the agreements for P2WPKH and P2WSH.
* [`Example.taprootFetched`](../BtcLean/Impl/ISA/RV64/SpendKeyFetched.lean)
  for a Taproot key spend with a fetcher, for every hash type and amount.
  [`Example.runs_taprootFetched`](../BtcLean/Impl/ISA/RV64/SpendKeyFetchedRun.lean)
  is the agreement.
* [`Example.taprootTree`](../BtcLean/Impl/ISA/RV64/SpendTreeState.lean) for a
  Taproot script path with a fetcher, a script and a control block.
  [`Example.runs_taprootTree`](../BtcLean/Impl/ISA/RV64/SpendTreeRun.lean) is
  the agreement.
* [`Model.keyEntry`](../BtcLean/Impl/ISA/X86/ModelKey.lean) for P2PK on
  x86-64.

These states show that the assumptions can hold together. They do not show
that the real Go runtime and secp256k1 package meet their contracts. In the
concrete library these calls evaluate the specification.

### Read this first

| Spend or observation | What the committed proofs establish | Where to start |
| --- | --- | --- |
| Two complete data pushes, each 0 to 520 bytes | Both btcd and both Core calls agree with Script on acceptance and rejection. Either push may be empty in any of its four encodings. Both Core status words hold the same code. | [`agree_boundedKeyHash_four_of_reads`](../BtcLean/Impl/ISA/Spend/KeyHashBoundedFour.lean) |
| Two complete data pushes, signature 0 to 520 bytes, key 1 to 520 bytes | Both btcd and both Core calls agree with Script on acceptance and rejection, including the public return and error observations. | [`agree_pushedKeyHash_four_of_reads`](../BtcLean/Impl/ISA/Spend/KeyHashPushedFour.lean) |
| Two complete data pushes, each 0 to 520 bytes | Both btcd calls agree with Script. This includes all four empty encodings of either argument. | [`agree_go_boundedKeyHash_of_reads`](../BtcLean/Impl/ISA/Spend/KeyHashGoBounded.lean) |
| Empty key, arbitrary bounded signature | The independent rule rejects for every flag set. Both btcd binaries agree on the first error under the flag condition below. | [Script rule](../BtcLean/Impl/ISA/Spend/KeyHashZeroKey.lean), [error fields](../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyErrors.lean) |
| Empty key, commitment differs from `HASH160([])` | Core RV64 runs from the loaded VerifyScript caller through RET. The caller observes zero, restored registers and error 11. | [`zeroKeyTrace_of_weight`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyTraceAll.lean) |
| Two empty pushes, commitment equals `HASH160([])` | Core RV64 runs from the loaded VerifyScript caller through RET. The caller observes zero, restored registers and error 2. | [`zeroKeyBothNullTrace_of_weight`](../BtcLean/Impl/ISA/RV64/VerifyBothNullTrace.lean) |
| Nonempty signature, empty key, commitment equals `HASH160([])` | The same caller observes zero with error 23 if DERSIG refuses the signature encoding, and error 2 otherwise. Both P2SH settings are covered. | [`zeroKeySignedTrace_of_weight`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeySignedTrace.lean) |
| Empty key on Core x86-64 | The public caller observes zero and the first error for both comparison branches and every bounded signature. | [`existsZeroKeyReturn_of_weight`](../BtcLean/Impl/ISA/X86/VerifyZeroKeyPublic.lean) |
| Empty key on both Core binaries | Both callers read the same status word: 11 for a wrong commitment, 23 for a refused signature encoding and 2 otherwise. | [`agree_core_zeroKey_of_weight`](../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyCore.lean) |
| P2PK, one nonempty push of at most 520 bytes, key 1 to 520 bytes | Core agrees with Script on acceptance and rejection, and the caller reads the matching status word. WITNESS implies P2SH. An empty signature is open. | [RV64](../BtcLean/Impl/ISA/RV64/VerifyStackPubKey.lean), [x86-64](../BtcLean/Impl/ISA/X86/VerifyStackAgree.lean) |
| One key push and OP_CHECKSIG, unlocked by 1 to 901 nonempty pushes | btcd RV64 agrees with Script on acceptance and rejection. The conditions on the caller, the image and the Go runtime are fields of `KeyEntry`. One [concrete state](../BtcLean/Impl/ISA/RV64/SpendKey.lean) meets all of them. | [`agree_keyScript`](../BtcLean/Impl/ISA/RV64/OpCheckSigAgree.lean) |
| The same spends on btcd x86-64 | NewEngine and Execute agree with Script. The conditions are the fields of `KeyEntry` for x86-64. | [`agree_keyScript`](../BtcLean/Impl/ISA/X86/OpCheckSigAgree.lean) |
| P2SH on btcd RV64, redeem script of one key push and OP_CHECKSIG | NewEngine and Execute agree with Script. The conditions are the fields of `HashEntry`, and one [concrete state](../BtcLean/Impl/ISA/RV64/SpendAgree.lean) meets all of them. | [`agree_scriptHash`](../BtcLean/Impl/ISA/RV64/ScriptHashAgree.lean) |
| P2SH on btcd RV64 around P2PKH | The same, with the same `HashEntry`. | [`agree_scriptHashKeyHash`](../BtcLean/Impl/ISA/RV64/ScriptHashKeyHashAgree.lean) |
| P2WPKH on btcd RV64, two witness items of at most 520 bytes | NewEngine and Execute agree with Script. The conditions are the fields of `ProgramEntry`, and one [concrete state](../BtcLean/Impl/ISA/RV64/SpendProgramRun.lean) meets all of them. With a fetcher the conditions are those of `ProgramFetched`, and [this state](../BtcLean/Impl/ISA/RV64/SpendProgramFetchedRun.lean) meets them. | [`agree_witnessKeyHash`](../BtcLean/Impl/ISA/RV64/ProgramSpend.lean), [`agree_programFetched`](../BtcLean/Impl/ISA/RV64/ProgramFetchedSpend.lean) |
| P2WSH on btcd RV64 around P2PKH, signature and key of at most 520 bytes | The same, with the same `ProgramEntry` and the code in `ScriptTools`. One [concrete state](../BtcLean/Impl/ISA/RV64/SpendScriptRun.lean) meets all conditions. With a fetcher, [this state](../BtcLean/Impl/ISA/RV64/SpendScriptFetchedRun.lean) does. | [`agree_witnessScriptHash`](../BtcLean/Impl/ISA/RV64/ScriptProgramSpend.lean), [`agree_scriptFetched`](../BtcLean/Impl/ISA/RV64/ScriptProgramFetched.lean) |
| P2SH on Core x86-64, around P2PK and P2PKH | VerifyScript agrees with Script. The P2SH flag is on and no script is empty. | [`agree_scriptHashPubKey`, `agree_scriptHashKeyHash`](../BtcLean/Impl/ISA/X86/ScriptHashAgree.lean), [loaded caller](../BtcLean/Impl/ISA/X86/ScriptHashLoaded.lean) |
| Taproot key spend on btcd RV64, a signature and at most one annex, every hash type | NewEngine and Execute agree with Script. With a fetcher for the spent output the conditions are the fields of `KeyFetched`. Without one they are those of `KeyEntry`, and ANYONECANPAY is excluded. One [concrete state](../BtcLean/Impl/ISA/RV64/SpendKeyFetchedRun.lean) meets all conditions for every amount and every signature and annex of at most 520 bytes. The key is a true stack item. | [`agree_taprootFetched`](../BtcLean/Impl/ISA/RV64/KeyPathFetchedSpend.lean), [`agree_taprootKey`](../BtcLean/Impl/ISA/RV64/KeyPathSpend.lean) |
| Taproot script path on btcd RV64 that the rule decides before the tapscript runs | NewEngine and Execute agree with Script, for a witness with any number of items, with and without a fetcher. The cases are a malformed control block, a wrong commitment, a leaf version other than 0xc0, an OP_SUCCESS opcode and a tapscript that does not parse. One [concrete state](../BtcLean/Impl/ISA/RV64/SpendTreeRun.lean) meets all conditions for every script and control block of at most 520 bytes. The run of a tapscript is open. | [`agree_treeFetched`, `agree_treeEarly`](../BtcLean/Impl/ISA/RV64/TreePathSpend.lean) |
| Taproot key spend on btcd x86-64, only the function `verifyTaprootKeySpend` | It returns nil exactly if Script accepts the signature. It is not joined to Execute. | [x86-64](../BtcLean/Impl/ISA/X86/TaprootSpendRun.lean) |
| Any input script with any output script, before P2SH, on btcd | Execute returns nil exactly if Script accepts both scripts. No opcode proof is a hypothesis. | [RV64](../BtcLean/Impl/ISA/RV64/LoopInput.lean), [x86-64](../BtcLean/Impl/ISA/X86/LoopSpendRun.lean) |
| P2SH around any redeem script of at most 520 bytes on btcd | Execute returns nil exactly if Script accepts the input. No opcode proof is a hypothesis. On x86-64, [NewEngine is joined](../BtcLean/Impl/ISA/X86/EngineDecides.lean) and one [concrete state](../BtcLean/Impl/ISA/X86/ModelEngineSpends.lean) meets all conditions for push-only input scripts. The witness flag is off there. On RV64 NewEngine is not joined yet. | [RV64](../BtcLean/Impl/ISA/RV64/LoopInput.lean), [x86-64](../BtcLean/Impl/ISA/X86/LoopRedeemRun.lean) |
| P2WPKH and P2WSH on both Core binaries, native and inside P2SH | VerifyScript agrees with Script. The witness is arbitrary, and a P2WSH script may have the opcodes whose handlers have a proof. | RV64: [native](../BtcLean/Impl/ISA/RV64/CoreWitnessAgree.lean), [nested](../BtcLean/Impl/ISA/RV64/CoreNestedAgree.lean). x86-64: [native](../BtcLean/Impl/ISA/X86/WitnessAgree.lean), [nested](../BtcLean/Impl/ISA/X86/NestedAgree.lean) |
| Taproot on Core x86-64, only the function VerifyWitnessProgram | It has the verdict of the rule for a key spend and for a script path with a tapscript. The run of the tapscript from the call of EvalScript is a hypothesis. | [Key path](../BtcLean/Impl/ISA/X86/CoreTaprootKeyPath.lean), [script path](../BtcLean/Impl/ISA/X86/CoreTapscriptSpend.lean) |
| Taproot leaf commitment, only that function of btcd on both architectures | It accepts exactly the leaves to which the program commits. On RV64 it is joined to Execute, see the script path above. | [RV64](../BtcLean/Impl/ISA/RV64/LeafCommitRun.lean), [x86-64](../BtcLean/Impl/ISA/X86/LeafCommitRun.lean) |

The two-push results live in `BtcLean.Impl.ISA.Spend.FlaggedConstructors`.
Read the statement before reusing a theorem. The transaction belongs to a
block within the weight limit. The spent coins follow input order, their
count equals the input count and both indexed lookups succeed. The spent
output has the exact P2PKH locking script with a 20-byte commitment.
WITNESS implies P2SH in the joint theorems. The P2SH flag can trigger a
saved stack copy even though the output is P2PKH.

For the two reads we need `Parses` as well as
`Token.readAll scriptSig = [signature, key]`. A failed third read could
otherwise leave the same prefix. The [bounded reader](../BtcLean/Impl/ISA/Spend/KeyHashBoundedReads.lean)
checks the data-push opcodes through 78. OP_0, PUSHDATA1, PUSHDATA2
and PUSHDATA4 can all encode an empty payload. Keep the original opcode
and width. [The fixtures](../Tests/P2pkhBoundedReads.lean) cover 25
pairs, length boundaries at 75/76, 255/256 and 520/521, truncation,
non-push opcodes and surplus tokens.

The malformed-input proof is separate.
[`Spend.Candidate.agree_four_of_weight`](../BtcLean/Impl/ISA/Spend/CandidateFour.lean)
covers a failed token read after 0 to 1,000 complete nonempty pushes
of at most 520 bytes each. Both scripts fit in 10,000 bytes. The locking
script can have any contents, including the 23-byte P2SH case.
Core reports 15. btcd reports 48 for an active P2SH match and 27
otherwise. The [23-byte regressions](../Tests/P2shMalformed.lean) exercise
that distinction. The separate Rattle suffix proof has a narrower domain.

### Which values the callers actually read

| Caller | Return PC | Verdict observation |
| --- | --- | --- |
| btcd RV64 | `0x5000` | A nil interface has a zero type word in register 11 for NewEngine, 10 for Execute. The error data pointer is in 12 or 11 respectively. |
| btcd x86-64 | `0x5000` | The type word is in register 3 for NewEngine, 0 for Execute. The data pointer is in 1 or 3 respectively. |
| Core RV64 | `0x6200` | Register 10 equals one on success. Read four bytes of script status at `0x4000`. |
| Core x86-64 | `0x5000` | Register 0 equals one on success. Read four bytes at `flagRegisters flags 9`. |

These addresses describe the proof callers. For a nonempty key,
`FourPushedKeyHashObserved.readbacks` and `.status` retain the actual
observations. `agree_pushedKeyHash_four_with` accepts a faithful object
representation and scratch choice. The reader corollary instantiates
the concrete point and pair representations and zero scratch.

For empty keys [`go_zeroKey_of_weight`](../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyAgreement.lean)
fixes the constructor states before quantifying over the independent
service scratch choices. [`agree_go_zeroKey_of_weight`](../BtcLean/Impl/ISA/Spend/KeyHashZeroKeyObserved.lean)
exhibits both caller states. `GoZeroKeyObserved.errors` and `.sameError`
read the error codes and description lengths. The binaries have different
addresses for some of the same descriptions.

1. WITNESS enabled with a nonempty witness returns constructor error 63.
2. A mismatched key hash returns EQUALVERIFY error 21 in Execute.
3. On a match, a nonempty signature with DERSIG enabled takes its
   [classified DER error](../BtcLean/Impl/ISA/Spend/ZeroKeyFault.lean)
   only if the encoding check fails. A permitted encoding still reaches
   [key parsing](../BtcLean/Impl/ISA/RV64/EngineWitnessZeroKeyParseDer.lean).
4. The remaining cases end in ErrEvalFalse, code 10. An empty signature
   skips the DER check.

### How the RV64 empty-key returns fit together

Use `BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged` and its sibling
`KeyHash`. Both headline theorems start from
[`zeroKeySigCall_of_weight`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeySigSelected.lean)
and extend its universal continuation over the admitted digest and
comparison replies. The machine outcome comes from the reached states.
Script supplies its own verdict and the last step compares the two.

1. The helper lemmas used to require a nonempty key.
   [`SignatureStore`](../BtcLean/Impl/ISA/RV64/VerifyVectorSignature.lean)
   now requires only a nonempty signature. The key header may be null.
   The positive-key proofs use the same lemmas through `AtSigCall.toVector`.
2. [`ZeroKeySigCall.encoding`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyEncoding.lean)
   splits on the measured DER test. A refusal takes
   [`ZeroKeyDerExit`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyDerExit.lean).
   Any other signature reaches the checker, which
   [returns zero](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyShape.lean).
3. [`selectZeroKey`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyConsume.lean)
   skips the null key and frees the signature. The null key resumes at
   EvalScript offset **7402**. A nonempty key resumes at 7398.
4. [`ZeroKeyTrace`](../BtcLean/Impl/ISA/RV64/VerifyZeroKeyTrace.lean)
   admits three more sites for a push longer than 28 bytes. They are the
   malloc at `0x5500`, the header copy at `0x5700` and the free at
   `0x5600`, each with its exact return link.

### Commit and verification ledger

| Revision | What changed or ran |
| --- | --- |
| `fe2c4268` | Base of the local `isa-p2pkh-rattle` work. The December 17 instructions below describe an earlier branch. |
| `d8d3a405` | Four-way P2PKH agreement with a bounded signature and a nonempty key. |
| `109dc91a`, `a85bac73` | Malformed suffixes including P2SH and the 23-byte fixtures. |
| `7e46e6c8` | Independent empty-key rejection. |
| `e1e706f1` | Last full ten-stage local replay. 9,894 main jobs, module audit, PathAudit, Sail, 173 Rattle modules, 4,343 GoProof jobs, lint, original btcd replay, negative controls and default fixtures passed. |
| `08cf15d7` through `311d55ac` | The first 19 queued commits. Both btcd architectures now cover bounded pairs including empty keys. `0ba63f73` joins the empty-key errors and `c147dd1f` adds the reader cases and tests. |
| `77d9bd4e`, `b2daa554` | Core RV64 mismatch trace and the matching EvalChecksig entry. |
| `cecc33c3` | 13 RV64 modules and 19 theorem registrations for the two-null continuation, false publication and returns. This is the last proof revision before pausing. |
| `21c7ac9b5` and the commit that adds `KeyHashBoundedFour` | Core x86-64 empty-key returns and the join of all four binaries for pushes of 0 to 520 bytes. The result of each check is in the commit message. |

**What ran on the commit that adds `KeyHashBoundedFour`.** The full
library build, the test modules with every axiom assertion, the module
audit, the path audit and the linter ran on a fresh Linux checkout. The
path audit needed new edges first. Shared lemmas such as
`BuiltPush.encodingSite`, `Released.itemAt` and `SigCall.push` had taken
over steps that the audit expected in their callers, so each stale edge
is now a chain through the shared lemma. One edge has no replacement:
`ZeroKeySigCall.encoding` no longer uses `ZeroKeyReturnState.cell`,
because `VectorAtSigCall.push` dropped that hypothesis.

**What ran on the commit that adds `agree_pubKey`.** The same checks: the
full library build, the test modules with every axiom assertion, the
module audit, the path audit and the linter. The caller image is now
stated for any locking script and any stack above the helper's room, so
the path audit names the generalised lemmas (`ScriptImage`, `AfterHash`,
`HashCall`, `recordFillWith` and similar) where it named the P2PKH
forms.

**What ran on the merge that adds `agree_scriptHash` and
`agree_scriptHashKeyHash` for btcd on RV64.** The same checks on the merged
tree. The path audit ran in nine separate parts, because one run of the
whole file needs more memory than the checkout had. `LoopObjects.of` has
taken over four steps of `PushReady.pushDataEffects`, so the audit now
names both.

**What ran on the merge that adds the four general theorems (`4d1aaf5b1`).** The
full library build, the test modules with every axiom assertion, the module
audit, the linter on `BtcLean` and `Tests`, and the comparison of the Lean images
with the four pinned binaries. The result of the path audit is in the commit
message of the next change to this page.

**What ran on the commit that adds `agree_every_four` (`ca174f30b`).** The full
library build, the test modules with every axiom assertion, the module audit and
the linter on `BtcLean` and `Tests`.

**What ran on the third round, which adds btcd's callers without cached hashes
and long witnesses on both machines (`0d2e9426c`).** The full library build and
all test modules (14,952 jobs), the module audit and the linter on `BtcLean` and
`Tests`. The comparison of the Lean images with the four pinned binaries, the
SpendCheck, EngineCheck, CoreSpendCheck, CoreCheck and BarrierCheck replays, the
original btcd replay and both sets of negative controls. All nine parts of the
path audit.

**What ran on the fourth round, which adds the signature caches (`ae638a2ab`).**
The full library build and all test modules (15,030 jobs), the module audit and
the linter on `BtcLean` and `Tests`. The comparison of the Lean images with the
four pinned binaries, the SpendCheck, EngineCheck, CoreSpendCheck, CoreCheck and
BarrierCheck replays, the original btcd replay and both sets of negative
controls. All nine parts of the path audit.

**What ran on the fifth and sixth round, which add Core's signature cache code,
btcd's concrete cache memory on RV64 and the hash functions (`6b4614a09`).** The
full library build and all test modules (15,512 jobs). The comparison of the
Lean images with the four pinned binaries, the SpendCheck, EngineCheck,
CoreSpendCheck, CoreCheck and BarrierCheck replays, the original btcd replay and
both sets of negative controls. All nine parts of the path audit. The audit now
names `obligationsBy` and `taproot_spendsBy`, because the x86-64 theorems use
these general lemmas and no longer the special cases `obligations` and
`taproot_spends`. `serializerVersionCall` on RV64 now holds for any writer, so
the audit asks its caller for the address of the SHA-256 writer. The two
affected blocks of the audit, the module audit and the linter on `BtcLean` and
`Tests` ran again on the successor commit. It adds the audit rule for code names
that Lean read as variables, opens one namespace and renames three tactics. The
changed modules and everything that imports them were built again there.

**What ran on the seventh round, which adds `accept_every_four`, btcd's
signature cache code on x86-64 and btcd's linked hash functions on RV64
(`d44eb8cf1`).** The full library build and all test modules (15,552 jobs), the
module audit and the linter on `Tests`. The comparison of the Lean images with
the four pinned binaries, the SpendCheck, EngineCheck, CoreSpendCheck, CoreCheck
and BarrierCheck replays, the original btcd replay and both sets of negative
controls. All nine parts of the path audit. In one of them `agree_every_four` no
longer used `EngineCaller.decides`, because its case for btcd on RV64 now comes
from `hashing_code`. The audit asks for `hashing_code` instead, and for the
linked hash code below it. The linter on `BtcLean` found one premise that
`BufferLoans.runs` did not use. The successor commit removes it. There the full
build, the changed block of the path audit, the module audit and the linter ran
again.

**What ran on the eighth round, which adds the block validation branch and the
joint theorems with block answers (`eab763d7d`).** The full library build and all
test modules (17,351 jobs), the module audit and the linter on `Tests`. The
comparison of the Lean images with the four pinned binaries, the SpendCheck,
EngineCheck, CoreSpendCheck, CoreCheck and BarrierCheck replays, the original
btcd replay, both sets of negative controls and all nine parts of the path audit.
The linter on `BtcLean` found 40 names: tactics of one name in both
architectures, definitions with an underscore and generated stage names. The
successor commit renames them. There the full build, the module audit, both
linters and the changed block of the path audit ran again.

**What ran on the ninth round, which adds btcd's block connection and coins,
the header chain, block parsing and the newer hash proofs (`d56bc905c`).** The
full library build and all test modules (19,138 jobs). All 16,887 library modules
are imported by the build. The module audit and the linter on `Tests`. The
comparison of the Lean images with the four pinned binaries, the SpendCheck,
EngineCheck, CoreSpendCheck, CoreCheck and BarrierCheck replays, the original
btcd replay, both sets of negative controls and all nine parts of the path audit.
The linter on `BtcLean` found 18 items: tactics of one name in both
architectures, two names with an underscore and unused premises. The successor
`b7bc139b0` fixes them. There the full build, the module audit, the linter and
the changed block of the path audit ran again. The module audit now needs about
16 GB of memory.

**What ran on the tenth round, which adds btcd's ConnectTip on RV64, the first
libsecp256k1 proofs and btcd's coin cache (`5e9a08959`).** The full library
build and all test modules (19,288 jobs), the linter on `Tests`, the comparison
of the Lean images with the four pinned binaries, the SpendCheck, EngineCheck,
CoreSpendCheck, CoreCheck and BarrierCheck replays, the original btcd replay,
both sets of negative controls and all nine parts of the path audit. The module
audit rejected two recursive inductive predicates, and the linter on `BtcLean`
found 32 items: generated definitions without a documentation string and unused
premises. The successor `5c219fd52` fixes them. There the full build, the module
audit, the linter and the changed block of the path audit ran again. The module
audit runs in batches and needs about 3 GB of memory.

**What ran on the eleventh round, which adds Core's thresholdState and btcd's
soft fork proofs on x86-64 and the linked secp256k1 parsers (`f7ce9032d`).** The
full library build and all test modules (19,347 jobs), the module audit, the
linters on `BtcLean` and `Tests`, the comparison of the Lean images with the four
pinned binaries, the SpendCheck, EngineCheck, CoreSpendCheck, CoreCheck and
BarrierCheck replays, the original btcd replay, both sets of negative controls
and all nine parts of the path audit. All passed on this commit.

**What ran on the twelfth round, which adds the linked secp256k1 parsers to
Core's RV64 spend theorems and Core's ReceivedBlockTransactions (`ce5ee6c82`).**
The same checks as the eleventh round, with 19,371 build jobs. All passed.

**What did not run.** GoProof and SailCheck have not run since `e1e706f1`. Plain
`lake test` downloads fixtures from mempool.space and blockstream.info, which
the checkout could not reach. Human review is open.

### Replay from the repository root after resuming

Use the existing branch. Check `git status` first, keep unrelated edits
and use one Lake writer per build directory. The previous full replay
took about 2 hours 25 minutes on this machine with four Lean threads.
The targeted run can reuse completed Lake outputs. There are no worker
PIDs to recover. Local log paths and cached input locations are in
`.notes/next.md` on the original machine.

```sh
git status -sb
git log -3 --oneline
git merge-base --is-ancestor cecc33c39c993e3637192779d311513230caa1e7 HEAD
cat lean-toolchain
export LEAN_NUM_THREADS=4
export GOENV=off GOWORK=off GOTOOLCHAIN=go1.26.11
lake build BtcLean.Impl.ISA.Spend.KeyHashGoBounded Tests.P2pkhBoundedReads \
  BtcLean.Impl.ISA.RV64.VerifyZeroKeySigTrace \
  BtcLean.Impl.ISA.RV64.VerifyBothNullResult \
  BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultReturned
lake build
lake exe module-audit
lake env lean -j2 Verification/ISA/PathAudit.lean
lake build GoProof
lake lint
go -C Verification/Btcd/RiscV run ./replay
go -C Verification/Btcd/RiscV run ./negative "$PWD/.lake/btcd-riscv64/btcd"
lake test
```

Use Lean 4.34.1 and the existing manifest. On a new checkout populate
the mathlib cache with `lake exe cache get` first. Check each exit
status. A build alone cannot replace the axiom or path checks. If a
dependency check fails, inspect the actual wrapper, its shared helper
and the projection it uses. The new DER proofs keep the public wrapper
types and check the moved dependencies inside the shared frame lemmas.
Retain the original caller assertions when following that split.

The [artifact instructions](../Verification/ISA/README.md#reproduce-the-inputs)
give the four executable hashes, preparation and per-target Lean checks.
Use btcd `4024e5693afc1284a35e3e4107b7e490ab2a666c` and Bitcoin Core
v28.0 `110183746150428e6385880c79f8c5733b1361ba`. Keep the original
btcd v0.26.0 RV64 replay separate. No client source or binary pin changed.

With `cache` set to the prepared artifact directory, `mach` to the
xv6iris checkout and `archive` to the pinned Rattle tarball, run these
checks separately. The native script takes two Git repositories and a
new output directory. Its inputs are git archives of the pinned commits.

```sh
go -C Verification/ISA test ./...
go -C Verification/ISA vet ./...
go -C Verification/ISA run . "$cache"
python3 -B Verification/ISA/negative.py "$cache"
bash Verification/ISA/sail.sh "$mach"
bash Verification/ISA/Rattle/replay.sh "$archive"
bash Verification/ISA/p2pkh/run.sh "$btcd" "$bitcoin" "$new_output"
```

The previous artifact replay checked the four linked images. A legal
finality instruction change on each target changed the observed result
from zero to one and the rebound cutoff proof failed. Earlier native
comparisons matched 2,400 P2PKH decisions per client, 1,248 true and
1,152 false. These are finite comparisons, separate from the Lean results.

### Trust boundary and later work

The local block executors check linked instructions, access conditions
and explicit service boundaries. [Sail](../Verification/ISA/sail.sh) uses
the model at xv6iris `5cb9df992c45829f6210b3e4176962d7b7a4c408`.
[Rattle](../Verification/ISA/Rattle/README.md#replay) at
`3237c1496bb7566637d2bacf51c67d8c984d4e56` independently checks the
two x86-64 finality functions through RET and selected Script intervals.
Those intervals include btcd signature encoding and empty signatures,
Core cleanup and selected malformed pushes. Neither model replay
establishes correspondence for every instruction in a full spend.
Keep the memory layout, runtime, allocator, scratch, hashing, parsing
and signature contracts visible. Never assume the verdict.

After the empty-key join, arbitrary legacy scripts, P2SH spends, native
and nested SegWit v0, Taproot key and script paths, upgrade cases,
sighashes, cache behavior and the full error domain remain. The final
theorems must account for every represented input, including the entry
conditions, termination and memory safety. Keep the existing two ISAs
as the priority. [ARM64](arm64.md) remains a design note. See
[issue 7](https://github.com/Roasbeef/btclean/issues/7) and
[issue 55](https://github.com/Roasbeef/btclean/issues/55) for the
binary proof and framework discussions.

## Historical handoffs

The entries below preserve earlier checkpoints and unrelated proof
work. For the ISA branch, the December 24 instructions above supersede
the old patch queues, paths and restart order.

## ISA proof checkpoint on December 17, 2026 (UTC)

The `isa-binary-proofs` branch contains the paused ISA work through
`e410e941`. The next milestone is **P2PKH acceptance and rejection with
consensus flags enabled** on btcd and Bitcoin Core, each on Linux RV64
and x86-64.

### What Lean checks today

[`KeyHashFixture.agree_p2pkh_four_of_weight`](../BtcLean/Impl/ISA/Spend/KeyHashLaxFour.lean)
relates the four observed Boolean returns to `scriptCheck .none coins i tx`.
The locking script is P2PKH with any 20-byte commitment. The unlocking
script consists of exactly two complete data pushes, each 1 to 520 bytes.
The bytes are arbitrary. The theorem covers every legacy hash-type byte,
malformed signatures, invalid keys and hash mismatches as well as success.
It requires a transaction in a block within the weight limit, a selected
input and corresponding spent coin, one coin per input in order, and a
faithful representation. The binary paths retain explicit runtime and
cryptographic contracts. The [artifact pins](../Verification/ISA/README.md)
are btcd `4024e569` and unchanged Bitcoin Core v28.0 `11018374`.

[`scriptCheck_keyHashFlags`](../BtcLean/Impl/ISA/Spend/KeyHashFlags.lean)
proves how flags change this verdict in the independent Lean rule. Start
with the clear-flags result, require strict DER when DERSIG is on, and
require an empty witness when WITNESS is on. The missing proof follows
the actual flags through all four binaries to their public returns.
Full Script agreement, including arbitrary legacy scripts, P2SH, SegWit
and Taproot, remains open.

### Evidence and restart order

1. Recheck `e410e941` before applying pending work. The saved log
   reports successful main and GoProof builds (8,474 and 4,343 jobs),
   clean module audits and a checked-path audit for the theorem above.
   The final shell exit status was lost. Repeat the full checks and run
   the paired RV64 Sail and [native fixture](../Verification/ISA/p2pkh/run.sh)
   replays. The earlier 2,400 matching native comparisons are finite evidence.
2. The next 27 flag and Sail patches remain in the original worktree's
   local archive. They apply together but still need a combined Lean
   build. The local handoff in `.notes/next.md` records the replay order
   and later drafts. A fresh checkout contains the proofs through
   `e410e941` and the [replay instructions](../Verification/ISA/README.md#reproduce-the-inputs).
3. Start with Core's conditional backup of the two stack entries after
   the unlocking script. P2SH can trigger this copy even for a P2PKH
   output. Connect both branches to the locking script, strict signature
   checks, cleanup and witness handling. Carry the flags through btcd's
   constructor and execution paths, then prove four-way agreement against
   the flag-dependent rule. Check success and each rejection path.

## December 8 snapshot

Updated December 8, 2026. This edition describes the tree at `49ff853` (the last code commit; this document's commit follows it) which is pushed: `origin/master` carries it, followed by commits that edit only this document. The section [Status on December 7](#status-on-december-7-2026) is current, and its first part, [Start here](#start-here), is the short version for a new session. It adds the SHRINCS work and two batches of five units each on top, and it supersedes the open lists but not the rest of the Script and consensus account of [Status on December 6](#status-on-december-6-2026), which still describes that work at `1ac6b3a`. Where the older material below disagrees with a newer section, the newer one wins. The plan is a [ladder](../wiki/verification-ladder.md): an independent Lean rule, then a Go-source proof that a btcd fork returns the same verdict, then binary proofs against the same rule. The earlier route, an instruction-level proof of the unchanged btcd ELF, led into the Go runtime and is now a later rung. Its checked leaves remain and are listed below.

Rung 1 is complete as a specification of Script, and since this batch it also states block acceptance. The independent Lean `ScriptCheck` is built from script numbers, SHA-1, RIPEMD-160 and HASH160, secp256k1 with key parsing and BIP340 verification, ECDSA with strict (BIP66) and lax DER parsing, the legacy, BIP143 and BIP341 signature hashes with the BIP342 extension and the Taproot script-path commitment, the interpreter core, and the spend modes with `scriptCheck (flags : Flags) : ScriptCheck`. The complete rule agrees with Bitcoin Core v28.0 data: 1,207 of 1,207 rows of `script_tests.json` (verdict and error name, the 457 policy-flag rows included), 120 of 120 rows of `tx_valid.json` (with Core's maximal- and minimal-flags checks), 84 of 84 script-decided rows of `tx_invalid.json`, and 4,252 of 4,252 checks over all 2,244 entries of `script_assets_test.json`. The build keeps a 22-entry asset sample; the full asset run is manual and was last done on December 2, 2026. The 9 `BADTX` rows of `tx_invalid.json` fail `CheckTransaction`, which is now a rule in the tree (`Consensus/CheckTransaction.lean`). Every Core v28.0 JSON vector file that concerns scripts or signatures runs from the tree ([Tests README](../Tests/README.md#core-vector-files)); the opcode table is compared on all 256 bytes with Core's source (`CoreOpcodeCheck`); three dumps of `feature_taproot.py --dumptests` and seventeen recorded mainnet spends agree; Core's `DoTest` flag-subset re-check is run deterministically (38,624 derived flag sets, none disagree) ([Differential runs](../Tests/README.md#differential-runs-against-bitcoin-core)). In `BtcLean`, `p` and `n` are proved prime and the secp256k1 group law, closure of `add`, the order of the generator and the cofactor fact are proved ([curve proofs](../BtcLean/Crypto/README.md)). The 36 spends whose expected error names had come from reading `interpreter.cpp` are now measured with Core v28.0's own `VerifyScript`, and Core's random `sighash_test` runs as 50,000 seeded draws against a transcribed `SignatureHashOld`; all agree. The block rule is described under [What landed](#what-landed-in-a5f0872784ad4b). An audit of [issue #20](https://github.com/Roasbeef/btclean/issues/20) found eleven of its twelve open boxes already done in the tree (now ticked); [issue #5](https://github.com/Roasbeef/btclean/issues/5) tracks the cryptographic boundary as a whole.

Rung 2 is under way. The repository is on Lean 4.34.1 with mathlib v4.34.1, and Perennial (`4b18a8f`) is a Lake dependency; the Go proofs are the non-default library `GoProof`. The fork is `roasbeef/btcd` branch `script-verify-goose` at `4024e569`, based on upstream btcd master at `2c467023`, with `github.com/decred/dcrd/dcrec/secp256k1/v4` replaced by branch `secp256k1-goose` of `Roasbeef/dcrd` at `0331d2c0`. A verdict corpus test records all 6,735 spends of Core's script vectors and the Taproot reference tests against a golden file from untouched v0.26.0. Where writing the contracts showed the library to differ from the specification, the fork follows the specification ([register](../Verification/Btcd/findings.md)). The Go-source statement is `newEngine_execute_any`: for a spend meeting its stated assumptions, the fork's `NewEngine` either returns an error and the Lean `verifyScript` fails the spend, or returns an engine on which `Execute` returns `nil` exactly when `verifyScript` accepts; `newEngine_execute_any_scriptCheck` is the same against `scriptCheck`. It is partial correctness. On this branch it is no longer vacuous, and it is composed with the translated package initialisation (`spendPathInit_newEngine_execute_any_scriptCheck`). [Proof guide](../Verification/Btcd/README.md#the-go-source-statement) · [Engine guide](../Verification/Btcd/Txscript/Engine/README.md) · [Init guide](../Verification/Btcd/Txscript/Init/README.md) · [Decisions D7 to D16](../Verification/Btcd/decisions.md#d7--write-the-independent-rule-before-extending-machine-proofs)

The unchanged-ELF proofs target the RISC-V binary whose digest starts with `58bdb794`. The hash, Go version, target settings and replay command are in the [artifact guide](../Verification/Btcd/RiscV/README.md). Those leaves are not on the critical path of the ladder and did not change in this batch; see the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md#the-tapscript-success-scan).

The [register of proof preconditions, assumptions and specification alignments](../Verification/Btcd/findings.md) lists what each Go proof assumes. Add an entry there whenever a proof needs a new precondition or a contract cannot be stated.

## Status on December 7, 2026

### Start here

Everything is pushed. `origin/master` carries the batch `9af8d90..6280c2c`: five units of work, their merges, seven review fixes and this document. The range `1db65ad..9af8d90` is one new track, SHRINCS, plus a CI fix; the range `9af8d90..be44415` is described under [What landed in the batch](#what-landed-in-9af8d90be44415). A second batch, `d492966..49ff853`, was pushed on December 8 and is described under [What landed in the second batch](#what-landed-in-d49296649ff853). No pull request is open.

SHRINCS is the hash-based signature scheme proposed for post-quantum spends in tapscript. The tree now has a Lean specification of it, transcribed from the Python reference of the BIP repository at `d1c8fdc`, and Goose proofs that btcd's Go implementation (the `shrincs` package of [btcsuite/btcd#2707](https://github.com/btcsuite/btcd/pull/2707) at `fb1633b`) computes that specification in `GenerateKey`, `Sign` and `Verify`. Detail is under [What landed](#what-landed-in-1db65ade917c4c).

Five gates (`lake build GoProof`, 4,343 jobs; `lake build`; `lake exe module-audit`; `lake lint`; plain `lake test`) exited 0 on `49ff853` on December 8, as they had on `be44415` (4,269 jobs) on December 7. The two long `lake test` runs behind environment variables, the full `script_assets_test.json` run and the SHRINCS runs behind `BTCLEAN_FULL_SHRINCS`, `BTCLEAN_SHRINCS_GO_CORPUS` and `BTCLEAN_SHRINCS_BIP_VECTORS` were not repeated. No commit after `1db65ad` changes a definition of the spend rule; the second batch changes no rule definition at all. One definition of the block rule changed: `signetSolution?` builds the rewritten script from a length proof instead of `CountedList.ofList?`; it returns the same value on every input, and the signet block tests pass unchanged.

CI passed on `9af8d90`: [run 47991359543](https://github.com/Roasbeef/btclean/actions/runs/47991359543), all three jobs, the kernel-conformance job included, so the fixes in `21409b8` and `9d51c9c` are confirmed. Pushes do not trigger workflows in this repository (a repository setting), so every run is a manual `workflow_dispatch` (`gh workflow run CI --ref master`). [Run 48003698380](https://github.com/Roasbeef/btclean/actions/runs/48003698380) on `6280c2c` also passed, all three jobs. [Run 48018506588](https://github.com/Roasbeef/btclean/actions/runs/48018506588) was dispatched on `8744792`, the second batch, on December 8 and its result has not been read. CI does not build `GoProof`, so neither the Go proofs nor the new closed-ownership check run there.

Each of the pull requests 43, 45, 46, 51 and 52 reports its own independent review pass. The merge of 51 and 52 conflicted in `Verification/Btcd/Shrincs/Audit.lean` and its `README.md`, where both append; both sides were kept, and the gates above ran on the result. No review covered the merged tree as a whole. The batch `9af8d90..d314577` had one independent review pass over the merged tree: no finding of a false, vacuous or Core-divergent statement, one medium finding (the closed-ownership check skipped private declarations) and several low ones, all fixed in `d314577..be44415`. The second batch had one independent review pass over the merged tree at `4efde5e`: no finding of a false or vacuous theorem, three medium findings that documentation claimed more than was proved, one redundant hypothesis and several low ones, all fixed in `4efde5e..49ff853`.

Where SHRINCS ranks against the priority list (Script and consensus in Lean, then the Go proofs, then the binary rung, then C++) is not recorded. Until the owner says, treat it as a separate track and take the next piece from whichever track the owner names.

Smallest next pieces:

1. Read the result of CI run 48018506588. Done on December 8: the push, comments on issues #10, #34, #41 and #54, and #39 closed with a comment.
2. Go: move the signature handlers to the verdict-form cache contract ([issue #34](https://github.com/Roasbeef/btclean/issues/34)). `SigCacheVerdictContract` and `ownSigCache` exist; what is left is `ownSigCache` of `vm.sigCache` in `ownSigView`, the key-length fact at the ECDSA call sites (`BaseRep`, the three multisig handlers), the key length and the `sigBytes`/`fullSigBytes` relation at the Schnorr call sites (`TapRep`), and then replacing `SigDeps.checkSignature`, `SigDepsResidual.sigCache` and `ExecHyps.sigCache`. An estimated thirty files. Until then every top-level Go statement, `wpBlockScripts` included, rests on the refinement form that [finding 44](../Verification/Btcd/findings.md) says a cache hit cannot meet.
3. Go, node path ([issue #10](https://github.com/Roasbeef/btclean/issues/10)): prove that the view `checkConnectBlock` builds gives each input the coin `UtxoSet.blockSpentCoinsCore?` gives (the hypothesis `hview` of `wpBlockScripts`), and the deployment-state facts behind btcd's six activation tests.
4. SHRINCS: the package initialiser ([issue #54](https://github.com/Roasbeef/btclean/issues/54)). It needs Perennial's `errors.New` proof, whose `errors.Assumptions` the consistency result must then carry, and the pinned Go 1.26.11 toolchain to regenerate and check the snapshot (this machine has 1.27.3).
5. The Script and consensus list of December 6: [issue #36](https://github.com/Roasbeef/btclean/issues/36), then [issue #24](https://github.com/Roasbeef/btclean/issues/24) and [issue #22](https://github.com/Roasbeef/btclean/issues/22), then the owner's scope decisions in [issue #42](https://github.com/Roasbeef/btclean/issues/42). The first three need mainnet chain data, which this machine does not have (its bitcoind datadir holds testnet3 to April 2018, its btcd datadir testnet4).
6. A CI job that builds `GoProof` ([issue #33](https://github.com/Roasbeef/btclean/issues/33)).
7. Spend shapes still outside `SignedInput` ([issue #56](https://github.com/Roasbeef/btclean/issues/56)): the P2SH-wrapped P2WSH form of `OP_CODESEPARATOR <pubkey> OP_CHECKSIG`, and an annex on the threshold or code-separator tapscripts.

Working rules added in this range, beside those listed under December 6: `lake lint` now runs one `runLinter` process per default root (about 2.8 GB at peak, down from about 21 GB), so the full lint fits a 16 GB machine; `generate_shrincs.py` in check mode needs a checkout of the btcd branch with the `shrincs` package at `fb1633b`; a worktree with a built `.lake` can be cloned copy-on-write into another (`cp -c -R`) instead of rebuilding, which matters because the disk had about 14 GB free on December 7.

### What landed in `1db65ad..e917c4c`

**SHRINCS in Lean ([PR 43](https://github.com/Roasbeef/btclean/pull/43), [PR 46](https://github.com/Roasbeef/btclean/pull/46)).** `BtcLean/Crypto/Shrincs/` transcribes the reference function for function as executable definitions over `List UInt8` and `Nat`: the address encoding, the tweaked hashes, WOTS-TW and WOTS+C, XMSS and the hypertree, FXMSS in both shapes, FORS, the SLH-DSA component, and key generation, signing and verification. `BtcLean/Crypto/HmacSha256.lean` adds the HMAC the two message PRFs use. [Module guide](../BtcLean/Crypto/Shrincs/README.md).

- `shrincsVerify_shrincsSign` (`Scheme.lean`): for a key pair `shrincsKeygen` returns from a 48-byte seed, every signature `shrincsSign` returns on a context of at most 255 bytes, with a state counter below `2 ^ 64` if one is given, is accepted by `shrincsVerify`. Both the stateless and the stateful path are covered, with no cryptographic assumption. It is completeness only; unforgeability is not stated.
- `Address.toBytes_injective`: the 22-byte address encoding is injective on in-range addresses. `AddressRange/` proves that the scheme stays in that range: each scheme function has a copy that takes its hash functions as arguments and requires an in-range proof at every address it builds, and the copy equals the original (`shrincsKeygenWith_eq_shrincsKeygen`, `shrincsSignWith_eq_shrincsSign` for a counter below `2 ^ 64`, `shrincsVerifyWith_eq_shrincsVerify`). The equalities show the copies compute the same values; they do not by themselves show that every hash call goes through the supplied oracle.
- `shrincsSfLeafSelect_counter_overflow`: on a balanced depth-64 structure a counter of `2 ^ 64` selects leaf 0 again. The reference does not exclude that counter; Go's `uint64` cannot express it.

Evidence, all finite comparisons: Lean reproduces the three CSVs of the btcd pull request (6 keys and 26 signatures, with eleven tampered variants of each signature rejected), pinned by SHA-256. Default `lake test` verifies every signature row, re-signs the stateful ones, and reproduces one key and one stateless signature. A differential corpus from a Go program in `Verification/Shrincs/gocorpus/` (3,693 verify cases, 62 sign cases, 20 keygen cases) agreed on every row when it was run for PR 43; it is not committed, and the test runs only when `BTCLEAN_SHRINCS_GO_CORPUS` names a directory. Lean, Go and the reference differ only where the reference is undefined (a context over 255 bytes; a public key that is not 48 bytes).

**SHRINCS in Go ([PR 45](https://github.com/Roasbeef/btclean/pull/45), [PR 52](https://github.com/Roasbeef/btclean/pull/52)).** `Verification/Btcd/ShrincsGoose/` is the Goose snapshot of the package, byte-compared by `generate_shrincs.py`; `Verification/Btcd/Shrincs/` holds the proofs, registered in `Shrincs/Audit.lean`. [Proof guide](../Verification/Btcd/Shrincs/README.md).

| Go function | Theorem | Statement |
| --- | --- | --- |
| `Verify` | `wpVerify_of` (`Verify.lean`) | Returns `shrincsVerify m s c (pkSeed ++ slRoot ++ sfRoot)` for every message, signature and context. A nil `pk` is outside it. |
| `GenerateKey` | `wpGenerateKey_of` (`GenerateKey.lean`) | For a 48-byte seed, returns `ErrInvalidStructure` exactly when `shrincsKeygen` fails, and otherwise a key holding the specification's secret and public key; any other seed length returns `ErrInvalidSeedSize`. |
| `Sign` | `wpSign_of` (`Sign.lean`) | For a key from `shrincsKeygen`, returns `ErrContextTooLong` for a context over 255 bytes, otherwise the bytes of `shrincsSign` with a nil error, or `ErrGrindExhausted` where the specification fails. `wpSign` is the form for any well-formed key with a valid structure. |

`shrincsVerify_goSign` says the specification accepts the signature `wpSign_of` describes under the public key the Go key holds. It is a statement about the specification's values. No single triple runs `GenerateKey`, then `Sign`, then `Verify`.

Under the headlines: the address encoders, `base2b`, the hasher over SHA-256 (with Go's SHA-256 `MarshalBinary` and `UnmarshalBinary`, snapshotted and proved), the message hashes, the WOTS, XMSS, hypertree, FXMSS and FORS layers for both verification and signing, and `leafSelect`. `generate_hmac.py` translates Go's HMAC on the path `hmac.New(sha256.New, key)` takes (`Txscript/Crypto/Hash/HmacGoose.lean`), and `wpHmacNew`, `hmacWriteSpec` and `wpHmacSum` prove it equal to `hmacSha256` for keys of 14 to 64 bytes; `wpPrfMsgSL` and `wpPrfMsgSF` follow.

What the SHRINCS Go statements assume:

- All triples are partial correctness.
- Code assumptions: `ShrincsCode`, `Sha256Code`, `Sha256MarshalCode`, `GenericSha256Executed` (finding 38 applies here as it does to Script), and for signing `HmacCode` and `PrfMsgCode`.
- `RecordApprovedSpec`, inherited from the Script proofs, and for signing `GodebugFips140NotOnly` (the `fips140` setting is not `only`).
- Package state as preconditions: `sha256Pkg`, `fips140Pkg`, and the error globals as read-only points-tos, because the `shrincs` package initialiser is not translated (it needs hmac's, which is dropped; see `ShrincsGoose/Dropped.txt`).
- Three Go-semantics hypotheses for operations the pinned Perennial has no step for: `SliceU32Semantics`, `ArrayEqSemantics`, `SliceToNodeContract`.

**Consistency of the three semantics hypotheses ([PR 51](https://github.com/Roasbeef/btclean/pull/51)).** An earlier, wider `SliceU32Semantics` proved `False` and made `wpVerify_of` vacuous; the axiom audit cannot see that. `semanticsHypotheses_consistent` (`SemanticsConsistent.lean`, over the model in `SemanticsModel.lean`) shows that from any model of `go.Semantics` and the four verification code assumptions, with an idempotent underlying-type function, a model exists in which the three hypotheses also hold. `SemanticsGuard.lean` pins the three statements and the hypothesis list of `wpVerify_of`, so widening one or adding one fails the build. The result is relative: Perennial provides no model of `go.Semantics`. It does not cover `RecordApprovedSpec`. At `9af8d90` it did not cover what signing and key generation add; the batch below extends it.

**CI ([PR 50](https://github.com/Roasbeef/btclean/pull/50)).** `21409b8` renames the module initializer the kernel bridge calls to the `btclean` package name. `9d51c9c` sets a lint driver that runs `runLinter` once per default root. Neither is confirmed by a CI run yet.

### What landed in `9af8d90..be44415`

Five units, each done by one agent in its own worktree, merged on the local branch `batch-5`, then reviewed once as a whole.

**Consensus residue ([issue #40](https://github.com/Roasbeef/btclean/issues/40), done).** `BlockInputsValidCore.exists_blockSpentCoinsCore?` derives the existence of Core's coin lists from the block input checks, and `ValidChain.feesRule_holds_of_blockInputsValidCore` is the fee statement without that hypothesis (`Consensus/InputMoneyRange.lean`). `Consensus/Networks/BlockChainWorkBound.lean` gives block-level fork choice under Core's wrapped work for testnet3 and testnet4 (at most 216,063 blocks), signet (at most 226,007) and regtest (fewer than `2 ^ 255` blocks, where work is twice the length). `clearSignetSection_length_le` and `clearSignetSection_length_lt` prove the signet rewrite never lengthens the commitment script, and `signetSolution?` uses that proof, which removes its unreachable branch.

**Sign-then-spend residue ([issue #39](https://github.com/Roasbeef/btclean/issues/39), one item left).** Completeness at `scriptCheck`, with no verification result as a hypothesis, for: Taproot key-path and single-key tapscript spends carrying an annex (`Spend/AnnexSpend.lean`); `OP_CHECKSIGADD` thresholds for any `1 ≤ k`, with `k` pushed as Core's script builder pushes it (`scriptCheck_thresholdTapscriptMinimal`, `Spend/ThresholdSpend.lean`); and a script that executes `OP_CODESEPARATOR`, in tapscript, bare legacy and P2WSH forms (`Spend/CodeSeparatorSpend.lean`). Both residuals of the opcode-position bound are closed: the tapscript `verifyTaproot` runs is a witness element, and the bound holds at every state `run` passes through (`Interpreter/RunStep.lean`, `Consensus/IndexWidth.lean`). Left: these six shapes are not disjuncts of the whole-block `SignedInput` statement, which still has the eleven shapes of December 6.

**Package state of the Go statement ([issue #32](https://github.com/Roasbeef/btclean/issues/32), done).** `ExtraPkgInit` is now `sync`'s package fact alone. `generate_secp.py` emits the allocation of `errSchnorrSTooBig`, `s256BytePointsOnce` and `s256BytePointsData` and a store function for the first; `Init/SecpInit.lean` proves them (`wpSecpAlloc`, `wpSchnorrAlloc`, `wpSchnorrVarsInit`), and `spendPathInit` runs them. In the pinned dcrd the two byte-point variables have no initialiser and the package has no `func init()` (the generator checks both), so Go's initialisation only allocates them. The precondition of `spendPathInit_newEngine_execute_any_scriptCheck` and `spendPathInit_validateInput` now owns no package variable. Added: one code assumption, `FuncUnfold scriptcrypto.spendPathSchnorrInit`, of the same kind as the other generated store functions. Removed: the unused `BytePointsInit`. Still trusted: that Go runs the package initialisers before the spend path, and that the generated allocation and store steps are their relevant part.

**Closed-ownership build check ([issue #33](https://github.com/Roasbeef/btclean/issues/33), CI part left).** `Verification/Btcd/ClosedOwnershipCheck.lean`, run by `ClosedOwnershipAudit.lean` (12,220 declarations of the spend-path libraries, SHRINCS included) and `ClosedOwnershipAuditFinality.lean` (97), fails `lake build GoProof` when a declaration, private ones included, has a hypothesis or structure field that is a closed entailment of owned state. Eleven existing declarations are allowlisted: the two refutation lemmas and nine that take the read-only points-to of a field-less `LittleEndian` value, which is satisfiable. A fixture asserts what is flagged and what is not. The module header lists what the check cannot see: ownership in a closed wand's conclusion, a closed entailment inside a conjunction or existential, ownership behind a variable or an opaque constant, and a second hypothesis on an allowlisted declaration. It does not run in CI, because CI does not build `GoProof`.

**Free list and signature cache ([issue #34](https://github.com/Roasbeef/btclean/issues/34), not done).** [Findings 43 and 44](../Verification/Btcd/findings.md) record why `BorrowContract`, `ReturnContract` and `SigCacheMethodContract` cannot be met by the real code as stated. The contracts on `batch-5` are unchanged. The free-list restatement is on the separate local branch `go-contract-soundness-freelist`, where `lake build GoProof` fails; see the next pieces above. Even restated, both free-list contracts stay assumed until the generator translates `Borrow`, `Return` and the initialiser of `binarySerializer`, and Perennial's channel specifications, stated for one fixed local context, apply to proofs generic in it. Finding 44 argues that the signature-cache contract's form, a weakest-precondition refinement of `verifySigCheck`, cannot be met by a cache hit under partial correctness, so it needs to become a specification of the verdict under a cache invariant; `sigcache.go` is not translated.

**SHRINCS consistency ([issue #53](https://github.com/Roasbeef/btclean/issues/53), done).** `hmacCode_extend`, `prfMsgCode_extend` and `signHypotheses_consistent` carry the HMAC and randomizer code assumptions to the extended model, so the consistency result covers `wpSign_of`; `semanticsHypotheses_consistent` already covered `wpGenerateKey_of`. `SemanticsGuard.lean` has one guard per headline, applying it to every argument with every binder typed, so an added, widened or restated hypothesis fails the build. The earlier `wpVerify_of` guard still built when a trailing hypothesis was added; that hole is closed. Outside the result, each as a hypothesis of the guard: `RecordApprovedSpec` (a triple, which the transport does not carry) and `GodebugFips140NotOnly` (a fact about an opaque string that no model of the step relation supplies).

### What landed in `d492966..49ff853`

Five units, each done by one agent in its own worktree, merged on the local branch `batch-6`, then reviewed once as a whole.

**Sign-then-spend shapes ([issue #39](https://github.com/Roasbeef/btclean/issues/39), done).** `SignedInput` (`Spend/SignedInput.lean`) has sixteen disjuncts. Added: `SignedKeyPathAnnex`, `SignedSingleKeyTapscriptAnnex`, `SignedThresholdTapscriptMinimal`, `SignedCodeSeparatorTapscript`, `SignedCodeSeparatorPayToPubKey` and `SignedPayToWitnessScriptHashCodeSeparator`, each the hypothesis list of its `scriptCheck_*` theorem. The minimal-push threshold disjunct replaces the `OP_k` one; `SignedThresholdTapscript` remains a definition and `SignedThresholdTapscript.signedThresholdTapscriptMinimal` proves it implies the new form, so no input that was covered is lost.

**Testnet3 data facts ([issue #41](https://github.com/Roasbeef/btclean/issues/41), the testnet3 coinbase half).** `scripts/testnet3_pre_bip34_coinbases.py` reads a bitcoind testnet3 datadir's block files read-only, walks back from Core v28.0's testnet3 `BIP34Hash` (block 21,111) to Core's genesis hash, and checks each header hash, each previous-hash link and each merkle root on the way. On the owner's local files (written April 2018) it reports 21,112 blocks on the path, 21,110 distinct coinbase txids at heights 1 to 21,110, no repeated pair, and no coinbase whose scriptSig begins with the push of a height in [21,111, 1,983,702). In Lean, `ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3` derives `PreBip34CoinbaseRepeatsUnspent` on testnet3 from `PreBip34RepeatPairs` and `PreBip34Indications` with empty lists, and `coreFresh_testnet3_of_preBip34Data` and `fresh_testnet3_of_preBip34Data` restate the freshness results under those two. They remain hypotheses: the script run is evidence about one copy of the chain, and no Lean test reads testnet3 blocks. `VersionBitsParams.testnet3_taproot_active_of_lockedIn` reduces testnet3's Taproot activation to its lock-in period. Taproot lock-in on mainnet and on testnet3 stays assumed; no v28.0 consensus rule reads either, and the local files end three years before the signalling.

**Block-level link to btcd ([issue #10](https://github.com/Roasbeef/btclean/issues/10), node path).** `wpBlockScripts` (`Verification/Btcd/Blockchain/BlockScripts.lean`): the `Validate` call that `checkBlockScripts` makes over all of a block's work items returns `nil` exactly when the `scripts` conjunct of `BlockConnects` holds. It is a statement about that call, not about `checkBlockScripts`, whose body logs, times the call and uses `HashCache` methods that are not proved. Its caller facts, listed in [finding 46](../Verification/Btcd/findings.md): the validator's flag word reads as the rule's flags (`hflags`, `hexceptions`); the transactions and Core's coin lists are the block's (`htxs`, `hcore`); btcd's view gives each input of a non-coinbase transaction the coin of Core's list (`hview`); no non-coinbase input has outpoint index `0xffffffff` (`InputsIndexed`, since btcd skips such inputs and Core checks them); the items are the ones `txValidateItems` builds (`hlen`); and `TxFits`. `wpBlockScripts_mainnet` discharges the flag facts on mainnet from height 481,824 outside the exception blocks when all six of btcd's activation tests are true. The Lean side is `BtcLean/Script/Spend/BlockItems.lean` (`scripts_iff_items`), and `Blockchain/FlagWordCore.lean` states exactly when btcd's flag word equals Core's block flags.

[Finding 45](../Verification/Btcd/findings.md): btcd's flag word lacks TAPROOT below its Taproot activation height (709,632 on mainnet) and WITNESS below 481,824, while Core's rule has both from genesis outside the two exception blocks. With btcd's built-in checkpoints enabled, the default, btcd runs no scripts at or below its last checkpoint (810,000), so the difference does not show on mainnet. `--nocheckpoints` or an empty checkpoint list removes that gate; the historical chain is still accepted, because fewer flags accept more. `GetSigOpCost` takes the same activation booleans and runs before the gate, so btcd's signature-operation cost can be below the rule's before the BIP16 timestamp and below 481,824 regardless of checkpoints; that is recorded and not proved.

**Free list and signature cache ([issue #34](https://github.com/Roasbeef/btclean/issues/34), free list done, cache restated).** `BorrowContract FL` and `ReturnContract FL` take the package fact `freeListPkg FL`, and the fact is threaded to every caller: `FL` is a parameter of `SighashContracts` and `SigDeps` and the field `ExecHyps.freeList`, and it sits in `ownSigGlobals`, `ExtraPkgState GF FL` and `spendPkg GF S FL`. `ExtraPkgInit GF FL` is `isPkgInit sync ∗ freeListPkg FL`, so the two composition theorems take the free-list fact as a precondition that no translated initialiser produces; the December 7 sentence that `ExtraPkgInit` is `sync`'s package fact alone is superseded. `FL` stays abstract, because Perennial's channel specifications are stated for one fixed local context and the Script proofs are generic in it, and both contracts stay assumed, because `Borrow`, `Return` and the initialiser of `binarySerializer` are not translated. For the signature cache, `SigCacheVerdictContract I` (`Engine/Sig/Go/SigCache.lean`) states the method's verdict under a cache invariant `I`, `ownSigCache sc` is "`sc` is nil, or some `I` meets the contract and holds of `sc`", and `wpCheckSignatureECDSA_ofSigCache` and `wpCheckSignatureSchnorr_ofSigCache` prove `checkSignature` returns the Lean verdict from it. Finding 44 is corrected: the Go cache keys on `(sigHash, cacheSig, pubKey)` and not on the check's kind, so the invariant alone does not give the verdict; the ECDSA triple also needs `cacheSig = sig` and a key that is not 32 bytes, and the Schnorr triple a 32-byte key and `sig = cacheSig.take 64`, all of which the engine's call sites meet. The handlers and every top-level theorem still use the refinement form; see the next pieces.

**SHRINCS keys and the composed statement ([issue #54](https://github.com/Roasbeef/btclean/issues/54), initialiser left).** `Verification/Btcd/Shrincs/Keys.lean`: `wpPubKey`, `wpStructure`; `wpPublicKeySerialize` (48 bytes) and `wpPrivateKeySerialize` (the specification's 82-byte secret key, `wpPrivateKeySerialize_of` for a generated key); `wpParsePublicKey` and `wpParsePrivateKey`, with `ErrInvalidKeySize` on a wrong length and `ErrInvalidStructure` on invalid structure bytes; the round trips on the programs, `wpParsePublicKey_serialize` and `wpParsePrivateKey_serialize`; and `wpSign_parsed`, signing with a parsed key. `wpGenerateSignVerify` (`SignVerify.lean`) chains `GenerateKey`, `Sign`, `PubKey` and `Verify` as nested weakest preconditions: for a 48-byte seed, a valid structure and a context of at most 255 bytes, a `Sign` result with a nil error verifies to `true`. Its code and semantics hypotheses are the union of the three headlines', and `SemanticsGuard.lean` has a guard for it. `ShrincsCode` gains two `FuncUnfold` fields for the parsers, which the consistency transport carries. This supersedes the sentence above that no single triple runs the three calls; the composition is in the logic, not a translated Go function.

### Where the December 6 edition is now wrong

- It said the tree at `1ac6b3a` was 56 commits ahead of `origin/master` and not pushed. That range is pushed.
- It listed as open: the coin-list existence lemma, block-level fork choice for the test networks, the signet length bound, the sign-then-spend residue (`k` above 16, executed `OP_CODESEPARATOR`, annex, the two opcode-position residuals), `ExtraPkgInit`'s three globals, and the closed-ownership guard being lemmas only. All are done in `9af8d90..be44415`, with the remainders named there. Its statement that `ExtraPkgInit` owns three package variables, repeated in its "What the Go statement still assumes" list and its "Go source triples" row, is superseded.
- Its last section says the full `lake lint` runs out of memory on a 15 GB machine and must be run module by module. `lake lint` now does that itself.
- It does not mention SHRINCS. Its Script, consensus and Script-Go statements were not re-checked claim by claim for this edition; the gates above pass on the tree, and no commit after `1db65ad` touches those modules except `Txscript/Crypto/Hash/`, which gained the HMAC snapshot and its proof.
- Its list of what waits on the owner mentions six `wip-handoff-*` remote branches. That was not re-checked. The SHRINCS branches (`shrincs`, `shrincs-goose`, `shrincs-goose-hash`, `shrincs-address-range`, `shrincs-go-hmac`, `shrincs-go-keygen`, `shrincs-go-semantics`, `shrincs-go-signing`, `ci-kernel-conformance-fix`) are all merged and have local worktrees; deleting them is the owner's call.

### What is deliberately open for SHRINCS

- **No security statement.** Completeness only, in Lean and in Go. Unforgeability is not stated, by design.
- **Untranslated Go:** the package initialiser, so the error globals stay read-only points-tos in the preconditions. The parsers, both `Serialize` methods, the getters and the composed statement are proved. [Issue #54](https://github.com/Roasbeef/btclean/issues/54).
- **HMAC outside 14 to 64 byte keys.** A shorter key calls `fips140.RecordNonApproved`, which has no translation; a longer key is hashed first, which the specification's HMAC does not do. SHRINCS uses 16- and 64-byte keys. A recorded limit.
- **The oracle-routing gap** of the `AddressRange` copies, stated in their module headers. A recorded limit.
- **SHRINCS in Script.** Nothing connects `shrincsVerify` to an opcode or to `scriptCheck`. The BIP is a proposal; whether the extended interpreter under `BtcLean/Script/Ext/` should carry it is the owner's decision.
- **Manual evidence runs.** The Go corpus and the regenerated BIP vectors are compared only when their environment variables are set; neither is committed.

## Status on December 6, 2026

### Start here on December 6

The newest Script and consensus work is the range `39da2f6..1ac6b3a`, pushed since. It does three things: it proves that honestly signed spends of the standard forms pass the spend rule, it extends the header and block rules to testnet3, testnet4, signet and regtest, and it retires the older, weaker premises of [issue #31](https://github.com/Roasbeef/btclean/issues/31). Detail is under [What landed](#what-landed-in-39da2f6head).

All six gates (`lake build`, `lake build Tests`, `lake exe module-audit`, `lake lint`, `lake test`, `lake build GoProof`) exited 0 on `1ac6b3a`, with `lake test` run with both `BTCLEAN_FULL_SOFT_FORK_BLOCKS=1` and `BTCLEAN_FULL_BLOCK_481824=1` (705 seconds from a filled fixture cache). `lake build GoProof` had nothing to rebuild there: no module it imports changed after `4cf2ba4`, where it was last built in full (4,200 jobs, exit 0).

Two passes by one independent reviewer covered `39da2f6..4cf2ba4` and then `4cf2ba4..1ac6b3a`. They found no statement that is false, vacuous on a reachable input, or different from Core v28.0, and they checked against Core: that the retirements weaken nothing, the timewarp rule, the signet rule, the script templates and sighash variants of the sign-then-spend theorems, the coinbase-maturity boundary, and the version-bits state machine. The second pass checked the work bounds and their inequality directions, the subsidy sum against `GetBlockSubsidy`, the vacuity argument for networks with BIP34 from height 1, and the quantifiers and eleven hypothesis bundles of the whole-block sign-then-spend statement. All findings were prose that claimed more than the theorems state; they are fixed in the commits after `1ac6b3a`, which change comments, doc-strings and READMEs only.

A read-only audit at `4cf2ba4` went through Core's consensus checks (`CheckTransaction`, `CheckTxInputs`, `CheckBlock`, the two contextual checks, `ConnectBlock`, `pow.cpp`, the interpreter) and found none missing from `BlockConnects` and `scriptCheck`. What is still short of "100% of Script plus block acceptance" is listed under [What is deliberately open](#what-is-deliberately-open): facts that need chain data, three decisions for the owner, and items the tree leaves outside by design.

Issues #29, #31, #37 and #38 are done or nearly done in this range but have not been updated or closed; issue #36's comment still says the maturity argument is not formalised, and it is. Nothing in this range has an issue comment yet.

The full `script_assets_test.json` run last passed at `a5b2f83` (December 2). No commit since changes a definition of the spend rule (`b7420f0` removes an unused strategy and a duplicate private lemma), so the run was not repeated.

Smallest next pieces, in priority order (detail in [What to do next](#what-to-do-next)):

1. Done: pushed and issues updated (#29, #31, #38 closed; #36 and #37 commented; #39 to #42 filed).
2. Discharge the mainnet data facts left under the coinbase-repeat hypotheses ([issue #36](https://github.com/Roasbeef/btclean/issues/36)); this needs a mainnet node or a dataset of the blocks below 227,931.
3. Coins at real, authenticated heights for block 481,824 and the soft-fork blocks ([issue #24](https://github.com/Roasbeef/btclean/issues/24), [issue #22](https://github.com/Roasbeef/btclean/issues/22)).
4. The owner's three scope decisions: node options for regtest and custom signet; whether to prove the codec's accepted domain equal to Core's decoder; whether agreement with Core should rest on a Lean model of Core's algorithms ([issue #6](https://github.com/Roasbeef/btclean/issues/6)).

Working rules that cost time when missed: `lake build GoProof` takes no `-j` flag; never run `lake update` or `lake exe cache get` in a worktree that should reuse a build cache (clone `.lake` copy-on-write instead); `generate_txscript.py` check mode needs the fork checkout at `4024e569`; concurrent `GoProof` builds on one machine can fail with "Too many open files in system" (a rerun passes); worktrees made with an agent's `isolation: worktree` are cut at `origin/master`, not at the branch tip, so a brief must say to fast-forward first; in zsh a gate list kept in a variable must be run with `eval`, or every gate exits 127 without running; a host restart stops background agents without a completion record, and a message to the agent's id resumes it from its transcript; an agent brief should say to commit working intermediate results, and to copy `Tests/fixtures` before running `lake test`, because concurrent runs stall on explorer rate limits.

### What landed in `39da2f6..HEAD`

**Sign-then-spend completeness at `scriptCheck` ([issue #38](https://github.com/Roasbeef/btclean/issues/38) and beyond).** Each theorem says: a spend of the named form whose signatures were produced by the signing specification (`Ecdsa.sign` with `Der.encode`, or `Schnorr.signWithNonce`) passes `scriptCheck`. No theorem takes a verification result as a hypothesis. Unforgeability is not stated anywhere.

| Spend form | Theorem (`BtcLean/Script/Spend/`) | Conditions kept as hypotheses |
| --- | --- | --- |
| Taproot key path | `scriptCheck_keyPath_tweakSecKey` (`KeyPathSpend.lean`) | `witness` and `taproot` flags on |
| Single-key tapscript | `scriptCheck_singleKeyTapscript` (`ScriptPathSpend.lean`) | same flags; path of 32-byte nodes within the depth limit |
| k-of-n `OP_CHECKSIGADD` | `scriptCheck_thresholdTapscript` | `1 ≤ k ≤ 16`, fewer than 1,000 keys, exactly `k` signers |
| P2PKH | `scriptCheck_payToPubKeyHash` (`P2pkhSpend.lean`) | signature bytes differ from the key hash (FindAndDelete); no witness when `witness` is on |
| P2WPKH, native and P2SH-wrapped | `scriptCheck_payToWitnessPubKeyHash`, `scriptCheck_payToScriptHashWitnessPubKeyHash` (`P2wpkhSpend.lean`) | the program hash is true as a stack element (a Core check); wrapped form: `witness` implies `p2sh` |
| P2PK | `scriptCheck_payToPubKey` (`P2pkSpend.lean`) | no witness when `witness` is on |
| m-of-n multisig: bare, P2SH, P2WSH, P2SH-P2WSH | `scriptCheck_multisig`, `scriptCheck_payToScriptHashMultisig`, `scriptCheck_payToWitnessScriptHashMultisig`, `scriptCheck_payToScriptHashWitnessScriptHashMultisig` (`MultisigSpend.lean`) | at most 16 keys of at most 75 bytes; legacy forms: no signature equals a key (FindAndDelete); P2SH: redeem script at most 520 bytes |

Under them: the compressed and hybrid SEC1 round trips (`Crypto/Secp256k1/PubKeyRoundTrip.lean`), a strict DER encoder with `parseStrict_encode`, `isStrict_encode` and `parseLax_encode` (`DerEncode.lean`), byte-level ECDSA completeness for compressed, uncompressed and hybrid keys (`verifyEncoded_encode_sign_*`), and a control-block builder with `parse_build` and `verifyScriptPath_build` (`Script/Taproot/ControlBlockBuild.lean`). The whole-block form is `connectBlockScriptsRule_holds_of_forall_signedInput` (`Spend/Block.lean`, `Spend/SignedInput.lean`): if every non-coinbase input of a block is signed in one of the eleven forms, the block's `scripts` conjunct holds. `ScriptFlagParams.mainnet_blockScriptFlags_p2sh_of_witness` supplies the flag condition on mainnet. Not covered: `k` above 16, scripts that execute `OP_CODESEPARATOR`, spends with an annex, and inputs of any other shape.

**32-bit indices (`Consensus/IndexWidth.lean`).** The Taproot sighash's input index cannot wrap for a transaction that passes `CheckTransaction`. The tapscript opcode position cannot wrap for a script that is a witness element of a block within the weight limit. Two residuals: no theorem says the tapscript `verifyTaproot` runs is an element of the input's witness (it is an element of `stripAnnex witness`), and the bound is on the position after a successful run, not at each intermediate `OP_CODESEPARATOR`.

**Other networks ([issue #29](https://github.com/Roasbeef/btclean/issues/29)).** `Consensus/Networks/` has the testnet3, testnet4, signet and regtest parameter sets with their genesis hashes kernel-checked. The BIP94 timewarp check is now one of the rules of `headerRule` (`Consensus/Header/Timewarp.lean`): `headerRule_holds_iff` has a sixth conjunct, and `headerRule_holds_iff_of_not_bip94` says the rule is the earlier one when BIP94 is off, so mainnet statements are unchanged. `BlockConnects` has a new `signet` conjunct (`Consensus/SignetSolution.lean`), a transcription of Core's `CheckSignetBlockSolution`; `ChainParams.signetChallenge` is `none` except on signet, and the conjunct holds for every block when it is `none`. `Tests/SignetBlocks.lean` (plain `lake test`) passes real signet blocks 2,016 and 199,999 and rejects five mutations. `Consensus/VersionBits/` has the BIP9 state machine with Core's `versionbits_tests` as guards; `mainnet_taproot_active_of_lockedIn` takes the lock-in as a hypothesis. A timewarp failure is reported under the `header` verdict.

**Retarget, chain work and fork choice ([issue #37](https://github.com/Roasbeef/btclean/issues/37)).** Compact-encoding idempotence is unconditional (`setCompact_getCompact_setCompact`); `RetargetArithmeticBounded` (decidable), a weaker condition than `RetargetBounded`, also covers the no-retargeting flag; `ValidHeaderChain.permittedDifficultyTransition` holds for general parameters. The mainnet work bound is `mainnet_chainWork_lt_of_length_le`, for chains of at most 216,063 headers; `pow_le_mainnetMaxChainWork_216064` shows the upper bound itself reaches `2 ^ 256` one header later. No theorem constructs a valid chain that attains the bound; that is argued in prose. `HeaderChain/MaxChainWork.lean` proves the same kind of bound for any retargeting parameters, the minimum-difficulty rule and BIP94 included, and `Networks/WorkBound.lean` gives the instances: 216,063 headers on testnet3 and testnet4, 226,007 on signet, and on regtest the exact `chainWork = 2 * length`. `Consensus/BlockChainWorkBound.lean` states block-level fork choice under the comparison Core performs: `preferredBlockChain_iff_coreBlockChainWork` under work below `2 ^ 256`, and mainnet forms for chains of at most 216,063 blocks. The 209,664-header theorems are kept and unused.

**Coinbase repeats, supply and `MoneyRange` ([issue #36](https://github.com/Roasbeef/btclean/issues/36), [issue #30](https://github.com/Roasbeef/btclean/issues/30)).** Coinbase maturity discharges the 91,812/91,842 half of `RepeatPairsUnspent` (`Consensus/CoinbaseMaturityRepeats.lean`). The hypotheses `RepeatPairsUnspent`, `PreBip34CoinbaseRepeatsUnspent` and `CoinbaseNewOrOverwrites` now quantify over spendable outputs only: Core never inserts an unspendable output, so the earlier forms were false at a repeat of a coinbase with such an output (shown by a guard on a hand-built coinbase). `ChainParams.SubsidyBelowMaxMoney` (decidable; a positive halving interval of at most 210,000) gives `ValidChain.totalValue_lt_maxMoney` for any parameters, and all five networks satisfy it. On a valid chain under that condition the input `MoneyRange` checks are implied by the other input checks, and the accumulated-fee check holds once Core's coin lists for the block exist (that existence is a hypothesis; no theorem derives it from `BlockInputsValidCore` yet) (`ValidChain.inputsValid_iff`, `ValidChain.feesRule_holds_of_inputs`, `Consensus/InputMoneyRange.lean`). On testnet4, signet and regtest, where BIP34 is active from height 1, `ValidChain.coreFresh` needs only `NoTxidCollision`, and `fresh` also needs the block's coinbase to repeat no earlier one, as on mainnet (`Networks/ValidChain.lean`).

**Retirements ([issue #31](https://github.com/Roasbeef/btclean/issues/31)).** Removed: `verifyLegacyStrategy`; the three mainnet-only retarget lemmas; the truncating `blockSigOpCostRule`; the five `*UtxoRule` forms and their bridges (`blockSpentCoins?` itself stays); `ancestorHash?` (`Bip30Enforced` reads `ancestorHeaders`); `TxBody.isFinal` (`blockFinalityRule` is stated with the lock-time checker); the lock-time field and clock parameter of `Tx.Admissible` and `applyChecked`. Five fields of `BlockConnects` are restated with `Rule.onCoins`, definitionally the same. `Tx.InputsValid` moved to `Consensus/InputsValid.lean` and `Tx.Admissible` extends it. Kept, with the reason in its module header: `Tx.Admissible.creates_do_not_overwrite`, the freshness hypothesis of `UtxoSet.totalValue_apply_of_admissible`.

### What landed in `1a0eff5..af85bec`

**Soft-fork rules isolated on real blocks ([issue #24](https://github.com/Roasbeef/btclean/issues/24)).** The activation blocks hold no spend the new rule decides, so `Tests/SoftForkBlocks.lean` adds three later real blocks. A changed transaction cannot keep the real proof of work, so each mutated block runs under a header forged at minimum difficulty (`Tests/SoftForkForge.lean`), beside the same forged header over the real transactions, which must connect. Each case reports the verdict and the script error of the mutated input; the control moves the rule's activation height past the block.

| Rule | Block | Mutation | Fails with | Control |
| --- | --- | --- | --- | --- |
| DERSIG | 388,383 | a real signature re-encoded with a padding byte | `scripts`, `SIG_DER` | connects |
| CHECKLOCKTIMEVERIFY | 388,432 | lock time 388,429 lowered by one | `scripts`, `UNSATISFIED_LOCKTIME` | fails with `EVAL_FALSE` |
| BIP112 | 419,464 | sequence `0x00400001` to `0x00400000` | `scripts`, `UNSATISFIED_LOCKTIME` | connects |
| BIP68 | 419,464 | sequence to `0x0040ffff` | `bad-txns-nonfinal (BIP68)` | connects |
| BIP68 | 419,464 | the coin recorded at 419,464 instead of 419,462 | `bad-txns-nonfinal (BIP68)` | connects |

Limits: the CHECKLOCKTIMEVERIFY control cannot connect, because the signature covers the lock time; the DERSIG block lies after CHECKLOCKTIMEVERIFY activation; no spend with both a signature and `OP_CHECKSEQUENCEVERIFY` was found in 419,328 to 420,577; coin heights come from an explorer without authentication and are real only for coins a rule reads a height from (coinbase coins and BIP68 inputs). Only the DERSIG case runs under plain `lake test`.

**The pre-BIP34 coinbase hypothesis ([issue #36](https://github.com/Roasbeef/btclean/issues/36)).** `Consensus/PreBip34CoinbaseRepeats.lean`: `ValidChain.coinbaseHeightPrefix_prefix_of_repeat` proves that a coinbase at or above the BIP34 height sharing a txid with an earlier coinbase forces the earlier scriptSig to begin with that height's push. `ValidChain.preBip34CoinbaseRepeatsUnspent` derives the old hypothesis from four data facts: `PreBip34RepeatPairs`, `RepeatPairsUnspent`, `PreBip34Indications`, `IndicatedCoinbasesDiffer`. `Tests/PreBip34Coinbases.lean` (plain `lake test`) checks on real blocks that 91,880 and 91,842 repeat 91,722 and 91,812, that 176,684 indicates 490,897 and the real 490,897 differs, and that 209,920 indicates 209,921 and they differ. Assumed on mainnet: no other two coinbases below 227,931 share a txid; no other pre-BIP34 coinbase indicates a height below 1,983,702; the coinbase outputs of 91,722 and 91,812 were unspent when repeated.

**Block 481,824 through the composed rule ([issue #24](https://github.com/Roasbeef/btclean/issues/24)).** `Tests/Block481824Connect.lean`, behind `BTCLEAN_FULL_BLOCK_481824=1`: the real block connects through `fastConnectBlockVerdict` from a state with the eleven previous real headers and the first header of its retarget period, and nine mutation cases fail on `header`, `stateless` (merkle root; witness commitment), `bad-cb-amount`, `scripts` (the native P2WPKH spend; a BIP143 amount) and `inputs` (a missing coin; a double spend). Cases that recompute commitments skip the header rule. Every coin is at height 0. `Tests/BlockScriptsFull.lean` now runs over Core's coin lists (`blockSpentCoinsCore?`); its 32 seconds against the earlier 646 is mostly the compiled secp256k1 fast paths, not the coin view.

**The cryptographic boundary, Lean side ([issue #5](https://github.com/Roasbeef/btclean/issues/5)).** An audit of the issue found its item 4 already done: the group law and the primality of the field and group orders are theorems. New: `Crypto/Secp256k1/EcdsaSign.lean` (`Ecdsa.verify_sign`, `verifyLowS_sign`, `verifyEncoded_sign`), `Crypto/Secp256k1/SchnorrSign.lean` (`Schnorr.verify_signWithNonce`, `Schnorr.verify_sign`, `liftX_of_onCurve`) and `Script/Taproot/TweakSign.lean` (`verify_signWithNonce_tweakSecKey`) prove that the verifiers the spend rule calls accept what the signing specifications produce, with no hypothesis about the curve. `docs/crypto-boundary.md` lists every boundary function with its contract and whether it is proved or trusted. `Tests/SignVerify.lean`: `Schnorr.sign` reproduces BIP340 vectors 0 to 3; the two ECDSA rows were written from memory, not fetched, and the test recomputes their RFC 6979 nonces. Not proved: the round trip of compressed SEC1 keys (so byte-level ECDSA completeness is for uncompressed keys), any DER encoder, and the composition of the key-path theorem with the spend rule and its sighash; unforgeability is not stated. These are [issue #38](https://github.com/Roasbeef/btclean/issues/38).

### What landed in `9390fee..161acf0`

**No repeated txid, and row 34 ([issue #27](https://github.com/Roasbeef/btclean/issues/27)).** `BlockConnects.outputs_length_le` derives the `2 ^ 32` output bound from the block's stripped-size checks, so `BlockConnects.blockSpentCoins?_eq_core` needs only freshness. `Consensus/BlockFreshOutpoints.lean` proves freshness inside one block wherever BIP30 is enforced, from `NoTxidCollision` over the block's own transactions (`BlockConnects.fresh_of_bip30Enforced`). `Consensus/ChainFreshOutpoints.lean` proves it over a valid chain: `ValidChain.coreFresh` (non-coinbase transactions of every block, against Core's running view, which is the row-34 case) and `ValidChain.fresh` (every transaction of a block whose coinbase repeats no earlier coinbase), with `_mainnet` forms. Two named hypotheses remain, both stated as definitions, neither an axiom:

- `NoTxidCollision` over the chain's own transactions. The global form `CollisionResistant Sha256.sha256d` is false for a hash into 32 bytes, so the theorems do not take it.
- `PreBip34CoinbaseRepeatsUnspent`: below 1,983,702, a block whose coinbase repeats a coinbase from below the BIP34 height recreates only outpoints that are still unspent. Nothing in the tree checks it against mainnet. Core's comments support it for the pairs 91,722/91,880 and 91,812/91,842 (`validation.cpp:2507-2511`). Core accepts a chain that breaks it (for example one whose block 490,897 replays block 176,684's spent coinbase), and such a chain gets no guarantee from these theorems.

Row 34 in `ConnectBlock.lean` is restated as conditional on the two hypotheses.

**Proof of work and fork choice ([issue #28](https://github.com/Roasbeef/btclean/issues/28)).**

- `ValidHeaderChain.mainnet_chainWork_lt` (`Consensus/HeaderChain/WorkBound.lean`): a valid mainnet header chain of at most 209,664 headers has work below `2 ^ 256`; `mainnet_coreChainWork_lt_iff` and `mainnet_preferredHeaderChain_iff_coreChainWork` restate Core's wrapped comparison under that length bound. The bound cannot reach today's height: the rules let a chain compress each period's timestamps and exceed `2 ^ 256` after about 107 periods (the reviewer re-derived this: `2016 * 2^32 * (4^K - 1) / 3 >= 2^256` near `K = 107.3`). Mainnet passed 209,664 headers in 2012, so no real chain meets the length hypothesis and `chainWork < 2 ^ 256` stays a hypothesis for real chains.
- `PreferredWithTieBreak` (`ForkChoice.lean`) refines `Preferred` with a node-supplied order on equal-work chains; `.preferred`, `.unique`, `exists_preferredWithTieBreak`. How Core assigns `nSequenceId`, pointer order and `preciousblock` stay node-local.
- `PowParams.permittedDifficultyTransition_calculateNextWorkRequired` for any parameters satisfying `RetargetBounded` (mainnet does: `mainnet_retargetBounded`). The no-retargeting flag without minimum difficulty is excluded by the predicate; no Core network uses it.
- `PowParams.blockProofEquivalentTime` (`Pow/EquivalentTime.lean`) with `blockProofEquivalentTime_of_mul`; `Tests/Pow.lean` runs Core's `GetBlockProofEquivalentTime_test` on 1,000 index triples from a fixed generator instead of Core's random draws.

**Fast checker ([issue #26](https://github.com/Roasbeef/btclean/issues/26)).** `Chainstate/CoinMap.lean` and `Consensus/ConnectBlockFast.lean` run block connection over a hash-map coin set. `fastConnectBlockVerdict_toChainState`, `fastConnectBlock_toChainState` and `fastConnectBlocks_toChainState` prove it equal to `connectBlockVerdict`, `connectBlock` and `connectBlocks` with no hypotheses, including which rule fails first. `UtxoSet`, `BlockConnects` and `connectBlockVerdict` are unchanged. With Euclidean field inversion and Jacobian scalar multiplication (each a `@[csimp]` equality), the fold over all 14,131 blocks takes about 16 seconds, down from about 5 minutes 20 seconds, and runs by default; `BTCLEAN_FULL_MAINNET_FOLD` is gone.

**Real blocks at the soft-fork heights ([issue #24](https://github.com/Roasbeef/btclean/issues/24)).** `Tests/SoftForkBlocks.lean` connects eleven real mainnet blocks through `connectBlockVerdict` under mainnet parameters, each with a mutation that fails on a named rule: 91,722, 91,812, 91,842, 91,880 (BIP30 and its exceptions), 170,060 and 692,261 (script-flag exceptions), 227,930 and 227,931 (BIP34), 363,725, 388,381, 419,328. All eleven passed on December 5 (104 seconds). Plain `lake test` runs the seven small ones; 170,060, 388,381, 419,328 and 692,261 need `BTCLEAN_FULL_SOFT_FORK_BLOCKS=1`, because they fetch several thousand spent-from transactions and CI keeps no fixture cache. Limits: each state holds stand-in headers outside the windows the rules read and only the coins the block spends, recorded at height 0, so coin maturity and BIP68 pass trivially and absence of created outpoints is not shown; block 363,725 is coinbase-only, and at 363,725, 388,381 and 419,328 no mutation isolates the newly active rule; the block hashes of 91,722, 91,812 and 227,930 and the header hash of 417,312 are pinned from an explorer.

**Block 481,824's scripts ([issue #25](https://github.com/Roasbeef/btclean/issues/25)).** `Tests/BlockScriptsFull.lean`, behind `BTCLEAN_FULL_BLOCK_481824=1`: all 5,192 inputs (4,673 P2PKH, 518 P2SH, 1 P2WPKH) pass `connectBlockScriptsUtxoRule` from a bundle of 4,150 earlier transactions pinned by SHA-256 (`fe38768b…11f0`), each txid recomputed in Lean; 646 seconds, measured once on a busy machine. Two coin mutations fail. The one P2WPKH input has no mutation. The rule run is the form over the tree's coin set, not the `scripts` conjunct over Core's view; the two differ only when an outpoint is recreated with an unspendable output. `scripts/fetch_block_481824_prevouts.py` rebuilds the bundle (about 2.5 hours across four explorers).

**Script evidence against Core v28.0 ([issue #20](https://github.com/Roasbeef/btclean/issues/20), [issue #22](https://github.com/Roasbeef/btclean/issues/22)).** `Tests/CoreErrorNames/`: a harness calling Core v28.0's `VerifyScript` (built from the tag by `run.sh`) records the `ScriptError` name of 36 spends, and the build checks that the recorded inputs equal the spends Lean builds, that Core's name equals the name read from the source, and that the Lean rule returns it; 36 of 36. `Tests/SighashRandom.lean` with `SighashRandom/RefTx.lean`: 50,000 seeded draws in Core's distribution against a transcribed `SignatureHashOld` that shares only SHA-256 with the rule; all agree, and 50,000 controls differ. The Core build used for the measurement was in a scratch directory and is not kept; `run.sh` documents how to rebuild it (exercised on Darwin arm64 only).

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

Evidence: `Tests/MainnetFold.lean`, under `lake test`, folds `connectBlockVerdict` over real mainnet blocks 1 to 14,131 through the hash-map checker proved equal to it (about 16 seconds), from btcd's pinned `blk_0_to_14131.dat`, with seven mutations at block 170. The soft-fork-era rules are exercised on real blocks one rule at a time, outside a chain state: block 481,824 through the codec, the stateless rule, BIP34 and finality; block 769,436 through the script rule from a UTXO set holding its spent coins (91 inputs: 16 P2PKH, 16 P2SH, 52 P2WPKH, 4 P2WSH, 3 P2TR; four mutations fail), the fee and the coinbase-amount rules. `Tests/SoftForkBlocks.lean` connects eleven real blocks at the soft-fork heights (91,722 to 692,261, all but 481,824) through the composed rule, each from a state with the real headers its rules read and only the coins it spends, with one mutation per block; the synthetic chain of `Tests/ConnectBlock.lean` checks one mutation per rule group. Core's `pow_tests` cases and the real retargets at 32,256 and 870,912 are in `Tests/Pow.lean`; headers 156,114 to 156,124 pass the composed header rule with stand-ins below the run (`Tests/HeaderChain.lean`).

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

The previous edition described `39da2f6`.

- It listed the compressed-key round trip, a DER encoder and the key-path composition as open. All three are proved, and completeness now reaches every standard spend form and a whole-block statement.
- It said only mainnet parameters exist and that there is no version-bits state. Four more networks and the BIP9 state machine are in the tree.
- It gave 209,664 headers as the length up to which the rules bound chain work. The bound is 216,063.
- It said `blockSpentCoins?_eq_core` relates the tree's coin lists to Core's. That bridge and the rules over the tree's coin lists are retired; `BlockConnects` and the tests read Core's view only.
- It listed `MoneyRange` redundancy and the retirement of the older premises as open. Both are done, the first for every network.
- It said four data facts sit under `PreBip34CoinbaseRepeatsUnspent`. `RepeatPairsUnspent` is now needed only for the 91,722/91,880 pair.

Before that, the first edition of December 5, at `784ad4b`; the status at `1a0eff5` is corrected first.

- The status at `1a0eff5` said no mutation isolates DERSIG, CHECKLOCKTIMEVERIFY or CSV on a real block, that block 481,824 had not been connected through the composed rule, that `PreBip34CoinbaseRepeatsUnspent` was unchecked, and that the cryptographic boundary was not started. All four are done on the branch, with the limits stated above.
- It gave 646 seconds for block 481,824's script run. That figure predates the compiled secp256k1 fast paths; the run takes about 32 seconds.
- Issue #5 says the curve specification owes a group-law proof and primality. Both are theorems in the tree.

- It listed pieces 1, 2 and 3 as next (real blocks at the soft-fork heights, block 481,824's scripts, the no-repeated-txid statement). All three are done on the branch, with the limits stated above.
- It said the error names measured against a v28.0 node were untouched. They are measured, and agree.
- It listed chain-work no-wrap, fork-choice ties, retarget beyond mainnet and `GetBlockProofEquivalentTime` as open with nothing proved. Each now has a theorem; what remains of each is in the open list.
- It said the fold took about 43 seconds for 4,032 blocks and that the full fold sat behind an environment variable. The full fold is the default, about 16 seconds.
- It said `blockSpentCoins?_eq_core` had two hypotheses. It has one, and `ValidChain.fresh` discharges that one under the two named hypotheses.
- Its ruling "fork-choice ties are not modelled" is superseded by `PreferredWithTieBreak`.

### Rulings not to re-litigate

Made by the owner, not to be reopened without new evidence:

- Finding 38: the Go daemon keeps the assembly SHA-256 (no `-tags purego`). The gap between Go's generic block function and the per-architecture one is handled in the binary (ISA) rung. Until then `GenericSha256Executed.block_unfold` is a named assumption.
- Translation obstacles in btcec and dcrd are fixed in the forks, not covered by trusted contracts.
- Issue #18, key-path item: discharge it with an unspendable NUMS internal key, with discrete-log hardness as a named hypothesis. Not started.
- December 5: close the Lean rule to full script plus block validation, difficulty, proof of work and fork choice before other work. A node built on another framework was considered and not pursued.
- December 5: the closed-globals fix lands as its own change after the `SigRep` and table items, with the initialiser composition on top. Done.

Design rulings recorded in the tree, which a reader should not try to undo:

- `BlockConnects` reads Core's running view (`applyCore`) by definition. The rules over the tree's own coin lists were retired on December 6; `UtxoSet.apply` and `blockSpentCoins?` remain for the supply accounting.
- December 6: the BIP94 timewarp check is inside `headerRule`, and the signet block solution is a conjunct of `BlockConnects`. The repeat hypotheses quantify over spendable outputs only.
- `connectBlockVerdict` specifies the verdict, not Core's reject string.
- `time-too-new` and assumevalid are outside `BlockConnects` because they read node-local state (rows 9 and 27).
- Chain work is unbounded `Nat`; Core's wrapped value equals it below `2 ^ 256`. A bound from the rules exists only for chains of at most 216,063 headers on mainnet (`mainnet_chainWork_lt_of_length_le`; the other networks' lengths are in `Networks/WorkBound.lean`), so for longer chains a statement about Core's wrapped comparison carries the bound as a hypothesis.
- Fork-choice ties: `Preferred` stays work-only; `PreferredWithTieBreak` takes the order as a parameter, and how a node builds that order is outside the statement.
- Collision resistance enters as `NoTxidCollision` over the transactions at hand, not as a global property of the hash, which is false.
- Tests that need thousands of explorer fetches or minutes of signature checks run behind an environment variable with the measured run recorded; plain `lake test` must pass on a machine with no fixture cache.
- Finding 36: the Lean rule carries Core's three Schnorr error codes; the Go refinement stays at verdict level unless the owner decides to change the fork.
- Query-list exactness is stated through oracle strategies, not as minimality (`OP_CHECKSIG OP_DROP` asks a query whose answer changes nothing).
- Collision resistance is a consumer hypothesis, never an axiom.

### What is deliberately open

Issue numbers are at the end of each bullet. Issues #25 to #28 are closed; what remained of them is in #24, #36 and #37. Issues #29, #31 and #38 are closed. The items that had no issue are now #39 (sign-then-spend residue), #40 (coin-list existence, test-network fork choice, signet bound), #41 (testnet3 and Taproot facts) and #42 (scope decisions).

Lean, block acceptance:

- **Mainnet data facts under the coinbase-repeat hypotheses.** `PreBip34RepeatPairs` and `PreBip34Indications` need every coinbase below 227,931; `RepeatPairsUnspent` is needed for the 91,722/91,880 pair only and needs the blocks between them or the coin set; `IndicatedCoinbasesDiffer` is checked on the real blocks by a test, not proved. Row 34 stays conditional on these and on `NoTxidCollision`, and cannot be closed unconditionally, because Core accepts chains on which the difference is real. [Issue #36](https://github.com/Roasbeef/btclean/issues/36).
- **Testnet3's pre-BIP34 facts.** BIP34 activates at 21,111 there, so `ValidChain.coreFresh_testnet3` keeps both hypotheses, and no list of testnet3's repeat pairs exists. Needs testnet3 chain data. [Issue #41](https://github.com/Roasbeef/btclean/issues/41).
- **Blocks whose coinbase repeats an earlier one** (91,842 and 91,880) are outside `ValidChain.fresh`; `coreFresh` covers their non-coinbase transactions. A recorded limit, since Core permits those repeats.
- **Coin heights in the block tests** are unauthenticated and real only where a rule reads them; block 481,824's coins are at height 0; five block or header hashes are pinned from an explorer. [Issue #24](https://github.com/Roasbeef/btclean/issues/24), [issue #22](https://github.com/Roasbeef/btclean/issues/22).
- **Default `lake test` fetches.** On an empty cache plain `lake test` fetches about 740 spent-from transactions (187 for 227,930, 551 for 227,931), about 80 headers, and now two signet blocks, and CI keeps no fixture cache. Moving the two mainnet blocks behind the variable is the owner's call. [Issue #42](https://github.com/Roasbeef/btclean/issues/42).
- **Chain work past the proved lengths** (216,063 headers on mainnet, testnet3 and testnet4; 226,007 on signet) stays a hypothesis, and attainment of the bound is not proved. [Issue #37](https://github.com/Roasbeef/btclean/issues/37).
- **Taproot deployment facts.** Mainnet lock-in is a hypothesis of `mainnet_taproot_active_of_lockedIn` (deriving it needs the 2021 signalling headers); testnet3's activation is not stated. No v28.0 consensus rule reads either. [Issue #41](https://github.com/Roasbeef/btclean/issues/41).
- **Node options.** Regtest's command-line options and a custom `-signetchallenge` have no constructor from options; any value is a `ChainParams`. Whether node options are in scope is the owner's decision. [Issue #42](https://github.com/Roasbeef/btclean/issues/42).
- **The codec's accepted domain.** Round trip and canonicality are proved; that the decoder accepts exactly the bytes Core's decoder accepts is covered by tests only (`Transaction/Tx.lean` defers it to `Impl/`). The owner's decision on scope. [Issue #42](https://github.com/Roasbeef/btclean/issues/42).
- **Agreement with Core is by transcription plus tests.** No Lean model of Core's own algorithms is proved equal to the rule, beyond the merkle computation. [Issue #6](https://github.com/Roasbeef/btclean/issues/6), loosely.
- **Tests that cannot fail.** Two guards in `Tests/Networks.lean` compare sides already proved equal. Removing tests is the owner's call. [Issue #42](https://github.com/Roasbeef/btclean/issues/42).
- **Soft-fork test cost.** About 4.5 ms per ECDSA check; `instDecidableCreatesNoUnspent` (`Bip30.lean`) computes the txid once per output. Time only. No issue.
- **Kept though superseded:** the 209,664-header work theorems, `headerRuleBip94` and `ValidHeaderChainBip94` (proved equal to the current forms), `Tx.Admissible.creates_do_not_overwrite` (needed; see above). Deleting public theorems is the owner's call.
- **Outside by design:** `time-too-new` and assumevalid (rows 9 and 27), checkpoints (row 6; a default v28.0 node enforces them and `PreferredBlockChain` does not), a genesis-hash collision above genesis.

Lean, Script:

- **Mainnet evidence.** A spend of a legacy scriptPubKey containing `OP_CODESEPARATOR` (needs a chain scan: a node with a transaction index, or a public dataset). [Issue #22](https://github.com/Roasbeef/btclean/issues/22).
- **Sign-then-spend residue.** The annex, any-threshold and executed-`OP_CODESEPARATOR` shapes are proved per spend but are not disjuncts of the whole-block `SignedInput` statement. [Issue #39](https://github.com/Roasbeef/btclean/issues/39).
- **The cryptographic boundary.** The Lean side of [issue #38](https://github.com/Roasbeef/btclean/issues/38) is done. Unforgeability is not stated, by design. Open on the Go side: the field, scalar and group contracts and the signature cache stay trusted; see `docs/crypto-boundary.md`. [Issue #5](https://github.com/Roasbeef/btclean/issues/5), [issue #34](https://github.com/Roasbeef/btclean/issues/34).

Go side:

- **`SigCacheMethodContract` and `BorrowContract`, pre-existing, cannot be proved of the real code as stated.** `BorrowContract` has precondition `True` but `Borrow` reads the package-level free list; `SigCacheMethodContract` takes no ownership of or invariant on the cache, while the real method can return a cached answer. Findings 43 and 44 give the restatements; the free-list one is half threaded on a local branch. [Issue #34](https://github.com/Roasbeef/btclean/issues/34).
- **The closed-ownership check does not run in CI,** because CI does not build `GoProof`. [Issue #33](https://github.com/Roasbeef/btclean/issues/33).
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
| secp256k1, BIP340 and ECDSA | Curve, key parsing, BIP340 verification and ECDSA with strict and lax DER are defined; all 19 official BIP340 vectors and 66 Wycheproof rows pass. Group law, closure, primality and the cofactor fact are proved. [Curve spec](../BtcLean/Crypto/README.md#btcleansecp256k1) | Sign-then-verify completeness is proved down to bytes and up to `scriptCheck`; unforgeability is not stated. The Go contracts stay trusted ([issue #5](https://github.com/Roasbeef/btclean/issues/5)). |
| Sighashes and Taproot | Legacy, BIP143 and BIP341/342 messages and the script-path commitment agree with Core's `sighash.json`, the BIP143 examples and the BIP341 wallet vectors. [Sighashes](../BtcLean/Script/README.md#legacy-and-segwit-v0-signature-hashes) · [Taproot](../BtcLean/Script/README.md#taproot-signature-message-and-script-path-commitment) | Nothing for the rule. |
| Interpreter, spend modes and `ScriptCheck` | Against Core v28.0: 1,207 of 1,207 `script_tests.json` rows, 120 of 120 `tx_valid.json`, 84 of 84 script-decided `tx_invalid.json`, 4,252 of 4,252 checks over `script_assets_test.json`. Query congruence and strategy exactness proved. [Spend modes](../BtcLean/Script/README.md#spend-modes-and-the-scriptcheck-value) | Error names are measured against Core v28.0 (36 of 36) and the random sighash test runs (50,000 draws). Two mainnet evidence items remain in [issue #22](https://github.com/Roasbeef/btclean/issues/22). |
| Header chain, proof of work, fork choice | `ValidHeaderChain`, `headerRule`, `getNextWorkRequired`, the BIP94 timewarp rule, the retarget for any `RetargetArithmeticBounded` parameters, work bounds for all five networks (mainnet: at most 216,063 headers), `Preferred` and `PreferredWithTieBreak` with Core's wrapped comparison at header and block level, `blockProofEquivalentTime`, the BIP9 state machine; all of Core's `pow_tests`, real retargets at 32,256 and 870,912, headers 156,114 to 156,124. [Pow](../BtcLean/Consensus/Pow/README.md) · [Header chain](../BtcLean/Consensus/HeaderChain/README.md) | Chain-work no-wrap stays a hypothesis beyond the proved lengths; the tie-break order is a parameter. |
| Block acceptance | `BlockConnects` (with the signet conjunct), `connectBlock_eq_some_iff`, `ValidChain`, `PreferredBlockChain`, `ValidChain.totalValue_lt_maxMoney` on all five networks, the input and fee `MoneyRange` checks shown redundant; the hash-map checker proved equal; freshness over a valid chain under two named hypotheses; mainnet fold 1 to 14,131, eleven real blocks at the soft-fork heights through the composed rule, blocks 481,824 and 769,436 per rule, block 481,824's scripts (manual), synthetic chain for every rule together. [Connecting a block](../BtcLean/Consensus/README.md#connecting-a-block) | Agreement with Core is by transcription plus tests. The mainnet data facts of [issue #36](https://github.com/Roasbeef/btclean/issues/36); authenticated coin heights. |
| Go source triples | Handlers, dispatch, loop, `NewEngine`, `verifyWitnessProgram`, sighashes, crypto leaves, SHA-256, the table and `ScalarBaseMultNonConst`; `newEngine_execute_any` and the composed `spendPathInit_newEngine_execute_any_scriptCheck`, non-vacuous since `0c8ba53` (vacuous at `a5f0872`, finding 42). [Go proofs](../Verification/Btcd/README.md) · [Init](../Verification/Btcd/Txscript/Init/README.md) | `ExtraPkgInit`'s three globals; that Go runs initialisers first; arithmetic and group contracts with `addNonConstInPlace` and `scalarPutBytesUnchecked`; `SigCacheMethodContract` and `BorrowContract` restated; finding 38; termination; the items of [issue #10](https://github.com/Roasbeef/btclean/issues/10). |
| Absolute finality | Goose/Perennial checks the translated Go helper; Lean checks finite return of the optimized RISC-V function. [Source proof](../Verification/Btcd/README.md) · [Binary proof](../BtcLean/Impl/Btcd/RiscV/Proof.lean) | Supply the transaction, height and clock selected by the active consensus rules. |
| RISC-V leaves (token framing, success scan, one-byte tokens, code separator) | Unchanged in this batch; see the [Script VM proof map](../Verification/Btcd/ScriptVM/README.md). | As recorded there; not on the critical path. |
| SHRINCS | Lean specification with `shrincsVerify_shrincsSign`; btcd's `Verify`, `GenerateKey` and `Sign` proved against it (`wpVerify_of`, `wpGenerateKey_of`, `wpSign_of`); reference vectors reproduced. [Lean](../BtcLean/Crypto/Shrincs/README.md) · [Go](../Verification/Btcd/Shrincs/README.md) | The code assumptions, the three semantics hypotheses (shown consistent for all three headlines), package state, partial correctness. No unforgeability statement. |
| Full spend check | `scriptCheck` agrees with Core's vectors; `newEngine_execute_any_scriptCheck` states, under the assumptions above, that the fork returns the same verdict. No theorem says a binary does. | Discharge the Go-side assumptions, then prove the binaries. |

## What to do next

The order follows the priority list: Script and consensus in Lean first, then the Go proofs, then the ISA rung, then C++.

1. Done: pushed and issues updated (#29, #31, #38 closed; #36 and #37 commented; #39 to #42 filed).
2. **Discharge the data facts of [issue #36](https://github.com/Roasbeef/btclean/issues/36).** A scan of the coinbases below 227,931 for `PreBip34RepeatPairs` and `PreBip34Indications`, and the blocks between 91,722 and 91,880 for `RepeatPairsUnspent`. Needs a mainnet node or a dataset. Exit: a pinned dataset and a test, or the facts proved from `decide` over it.
3. **Real, authenticated coin heights** for block 481,824 and the soft-fork blocks ([issue #24](https://github.com/Roasbeef/btclean/issues/24), [issue #22](https://github.com/Roasbeef/btclean/issues/22)). Exit: heights checked against a header chain the test holds, or the limit restated as permanent.
4. **The owner's scope decisions,** then the work each implies: node options for regtest and custom signet (small); the codec's accepted domain against Core's decoder (medium to large); a Lean model of Core's algorithms ([issue #6](https://github.com/Roasbeef/btclean/issues/6)).
5. **Smaller Lean items.** The coin-list existence lemma; block-level fork-choice forms for the test networks; the mainnet evidence item of [issue #22](https://github.com/Roasbeef/btclean/issues/22); the sign-then-spend residue. Rerun the full asset run whenever the spend rule changes.
6. **Go proofs** ([issue #10](https://github.com/Roasbeef/btclean/issues/10), [issue #23](https://github.com/Roasbeef/btclean/issues/23)):
   - Finish the free-list threading on `go-contract-soundness-freelist`, then restate `SigCacheMethodContract` as a verdict specification (findings 43 and 44). Exit: `lake build GoProof` passes with both restated, and each is proved or its finding says why it stays assumed.
   - Link `checkBlockScripts` to the `scripts` conjunct of `BlockConnects`. Then the remaining #10 items: the six policy flags, the loop-side conditions of `removeSignature` and `calcSignatureHash`, the `HashCache` methods, deployment facts, termination.
   - Rewrite the mechanical doc-strings under `Verification/` so each states its claim.
7. **The binary rung** ([issue #7](https://github.com/Roasbeef/btclean/issues/7)), including finding 38's per-architecture SHA-256.
8. **The C++ question:** whether to evaluate LLVM IR as a shared layer, or to prove Core's binary directly ([issue #6](https://github.com/Roasbeef/btclean/issues/6)).
9. **SHRINCS**, a separate track whose rank the owner has not set: [issue #54](https://github.com/Roasbeef/btclean/issues/54): the parse, serialize and getter triples and the composed round trip (see [Status on December 7](#what-is-deliberately-open-for-shrincs)).
10. **LeanScript**, ranked below the first item: [issue #18](https://github.com/Roasbeef/btclean/issues/18), [issue #16](https://github.com/Roasbeef/btclean/issues/16), [issue #15](https://github.com/Roasbeef/btclean/issues/15), [issue #14](https://github.com/Roasbeef/btclean/issues/14), [issue #19](https://github.com/Roasbeef/btclean/issues/19); and the unfinished pieces on `wip-handoff` (the free list and `JOINK_2`).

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

`lake test` folds `connectBlock` over all 14,131 mainnet blocks of the
fixture, in about 16 seconds. Two longer runs are manual:
`BTCLEAN_FULL_SOFT_FORK_BLOCKS=1 lake test` (four large real blocks) and
`BTCLEAN_FULL_BLOCK_481824=1 lake test` (block 481,824's scripts and its
run through the composed rule, once its bundle is in `Tests/fixtures/`).

The build keeps a 22-entry sample of `script_assets_test.json`. The full run
over all 2,244 entries is manual; the sharded script takes about half an hour on 16 cores (single-threaded, about an hour and a half):

```sh
Tests/ScriptSpend/full-run.sh 12
```

`lake lint` runs one linter process per default root, about 2.8 GB at peak,
so it fits a 16 GB machine.

At each proof milestone update the affected row, its baseline, evidence and next
acceptance check. Add dated measurements and counterexamples to the
[lab notebook](../Verification/Btcd/log.md). Keep the implementation map and
replay details in the [proof wiki](../Verification/Btcd/ScriptVM/README.md).
This handoff follows Loom's convention of recording the baseline for each
changed area and linking to its evidence. [Loom handoff at the inspected revision](https://github.com/Roasbeef/loom/blob/aee47b25cfe6ab22abba60859012bcec7035556a/docs/next.md)
