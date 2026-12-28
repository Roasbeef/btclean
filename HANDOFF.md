# Handoff: btcd's block connection on RV64

This is the state of branch `wip/project-thread-rx6vlg` on 2026-12-28. The work is part F of
`docs/block-validation.md` for the RV64 binary of btcd 45552f56 (Go 1.26.12, SHA-256
`1c4c29ff...`). Everything below is about that binary. The x86-64 port is on
`wip/project-thread-hyi53f`.

The target is the block connection functions that changed with the new pin, joined up to
`checkConnectBlock` and `connectBlock`, and an example with a whole block.

## Proved on the new binary

| Function or part | Address | Theorem (in `BtcLean/Impl/ISA/RV64/Chain`) |
|---|---|---|
| `blockScriptFlags` | 0x2fbf58 | `leads_btcdScriptFlags`, `BtcdScriptFlags.lean` |
| `canFastAdd` | 0x2ee118 | `leads_btcdCanFastAdd`, `BtcdFastAdd.lean` |
| `NodeByHeight` | | `leads_viewNode`, `BtcdViewRead.lean` |
| `fetchInputUtxos`, `findInputsToFetch` | 0x2f8c90 | `leads_fetchInputs`, `BtcdFetchInputs.lean` |
| `GetSigOpCost` | 0x2fd358 | `leads_sigCost`, `BtcdSigCost.lean` |
| `CheckTransactionInputs` | 0x2fba38 | `leads_checkInputs`, `BtcdInputAll.lean` |
| view `connectTransaction` | 0x2f7cf0 | `leads_callConnect`, `BtcdConnectCall.lean` |
| `checkConnectBlock`, flags and transactions | 0x2fc1a8 to 0x2fc2a4 | `leads_joinSetup`, `BtcdJoinSetup.lean` |
| `checkConnectBlock`, loop over the transactions | 0x2fc2a4 to 0x2fc3da | `leads_joinInputs`, `BtcdJoinInputs.lean` |
| `checkConnectBlock`, amount of the coinbase | 0x2fc3da to 0x2fc450 | `leads_joinAmount`, `BtcdJoinAmount.lean` |
| `checkConnectBlock`, four error returns | 0x2fc35c, 0x2fc318, 0x2fc48a, 0x2fc57a | `BtcdJoinErrors.lean` |

These modules build. The four parts of `checkConnectBlock` are not in `Tests/AxiomAudit.lean`
yet. `#print axioms` on them shows only the axioms that the audit allows.

The rule for the loop changed with the code. `CoinTable.Joins` in `BlockRules/BlockJoin.lean` now
carries the signature operation cost and the fees together, over the view as it changes from
transaction to transaction. `CoinTable.CostsOk` is gone.

## Half done: the rest of checkConnectBlock

These four files do not build. They are not imported from `BtcLean.lean`, and each says
UNFINISHED at the top. They still describe the old binary, but the structure of the proofs should
carry over, as it did for the parts above.

| File | New code | What to change |
|---|---|---|
| `BtcdJoinLocks.lean` | loop head 0x2fc514, exit 0x2fc5c8 | addresses, frame, slots |
| `BtcdJoinForks.lean` | 0x2fc456 to 0x2fc5d0 | the branch reads bit 0x10 of the flag word, there is no call for the deployment |
| `BtcdConnectEnd.lean` | 0x2fc5d0 to the return | the flag word is ready, there is no call for Taproot; copy loop at 0x2fc5f8 |
| `BtcdJoinBody.lean` | all from 0x2fc1a8 | join the new parts |

There is no proof yet for the call of `canFastAdd` at 0x2fc450.

Facts for these proofs, with `x` the stack pointer of the caller:

- The frame has 232 bytes, so the stack pointer is `x - 232` (`18446744073709551384`).
- `JoinState`, `JoinKept`, `JoinSetup`, `RuleState` and `BtcdConnectArgs` are up to date.
  `JoinClock` is not. Its new slots are: wall `x - 112`, seconds `x - 120`, count `x - 128`.
- The result of `canFastAdd` is one byte at `x - 181`. The word of the script flags has four
  bytes at `x - 180`.
- The loop over the lock times keeps its index at `x - 136` and its place at `x - 8`.
- At 0x2fc5d0, X10 has the result of `canFastAdd` and X12 has the flag word, on both paths.
- `JoinCode` needs the images `BtcdIndexRV64` and `BtcdViewRV64` too, for `canFastAdd`.
- `canFastAdd` writes the two mutex words, which are not in `joinWrites`. The plan is to put them
  in front of the ranges `ks` of the state, call the function with them as the pool of
  `leads_renew`, and show that they are the same again because both locks are free before and
  after.
- `JoinAccepts` in `BtcdJoinBody.lean` skips the scripts by `AboveCheckpoint`. The new code skips
  them if `FastAddable` holds, so that condition has to change.

## Next

1. Finish the four files above, and add the joined theorem to `Tests/AxiomAudit.lean`.
2. Prove the start of `checkConnectBlock`, 0x2fc0d0 to 0x2fc1a8: the genesis check, the
   comparison with the best hash, the BIP30 check and the call of `fetchInputUtxos`.
3. Prove `utxoCache.fetchEntries` (0x2f4c78, closure 0x2f51b8) and `mapSlice.put` (0x2f4488,
   deferred call 0x2f4698).
4. Prove `connectBlock` (0x2def70, closures 0x2df3b8, 0x2df308 and 0x2df2c0, deferred call
   0x2df390). It uses `updateWithUtxoFlush` (0x2f5f18).
5. Run the joined theorem on an example with a whole block. This needs more images in the shared
   model.

## Assumed

- `CoinLibrary` in `CoinLibrary.lean` has contracts for `checkConnectBlock`,
  `countSpentOutputs`, `connectTransactions` and `connectBlock`. The proofs of the callers use
  them, and none is replaced by a proof yet.
- `CacheLibrary` in `Go/CoinCache.lean` has the contract for `fetchEntries`.
- `sliceMapLibrary` in `BtcdSliceLibrary.lean` takes the contract for `mapSlice.put`.
- `ScriptStates` in `ScriptStates.lean` has the contract for `checkBlockScripts`, which starts
  goroutines.
- `CoinRuntime`, `SortLibrary` and `IndexLibrary` have the contracts for the Go runtime and
  library functions, among them maps, allocation, `fmt.Sprintf` and sorting.
- `SigOpLimit` says that the word 80000 at 0x5e2f90 is mapped. Only an error message uses it.

## Known problems

- `ContextParts.lean` fails at lines 116 and 118 on the new pin, so nothing that imports it
  builds. It belongs to the move to the new pin, not to this part.
- There was no full build of `BtcLean.lean` on this branch after the move. Of the 1986 modules
  under `RV64/Chain` that it imports, 1179 had no build output here, so other failures are
  possible.
