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
| `checkConnectBlock`, call of `canFastAdd` | 0x2fc450 to 0x2fc456 | `leads_joinFast`, `BtcdJoinFast.lean` |
| `checkConnectBlock`, switch for the lock times | 0x2fc456 to 0x2fc5d0 | `leads_joinForks`, `BtcdJoinForks.lean` |
| `checkConnectBlock`, loop over the lock times | 0x2fc514 to 0x2fc5c8 | `leads_joinLocks`, `BtcdJoinLocks.lean` |
| `checkConnectBlock`, scripts and end | 0x2fc5d0 to the return | `leads_joinScripts`, `BtcdConnectEnd.lean` |
| `checkConnectBlock`, all from the flags on | 0x2fc1a8 to the return | `leads_joinBody`, `BtcdJoinBody.lean` |
| `checkConnectBlock`, four error returns | 0x2fc35c, 0x2fc318, 0x2fc48a, 0x2fc57a | `BtcdJoinErrors.lean` |

These modules build. `leads_joinBody` joins the parts of `checkConnectBlock` and is in
`Tests/AxiomAudit.lean`. `#print axioms` on it shows only the axioms that the audit allows.

The rule for the loop changed with the code. `CoinTable.Joins` in `BlockRules/BlockJoin.lean` now
carries the signature operation cost and the fees together, over the view as it changes from
transaction to transaction. `CoinTable.CostsOk` is gone.

The function accepts a block exactly if `JoinAccepts` holds. It skips the scripts if
`FastAddable` holds: the block is in the best header chain, its status has no failure, and a
checkpoint is above it. The function writes the two mutex words that `canFastAdd` locks. They are
part of the ranges that are the same behind the call, if both locks are free before it.

## Half done: the start of checkConnectBlock

The start is 0x2fc0d0 to 0x2fc1a8. Its callees are proved on the new binary:
`bip0030CheckNeeded` (0x2f9440, `leads_repeatNeeded`), `checkBIP0030` (0x2fb700,
`leads_repeatAll`) and `fetchInputUtxos` (`leads_fetchInputs`). What is left is to join them.

| File | State | Contents |
|---|---|---|
| `CheckGiven.lean` | builds | all inputs of the function, and `CheckGiven.extend`: they stay inputs when a load adds new ones |
| `CheckState.lean` | builds | `CheckState` between two checks, and `CheckKept` and `CheckView` for the results |
| `BtcdCheckFetch.lean` | UNFINISHED, has a `sorry`, does not build, not imported | `leads_checkFetch`, 0x2fc196 to the return |

The statement of `leads_checkFetch` is a draft and nothing has checked that it is provable. The
steps that are left:

1. In `leads_checkFetch`, the case `rest` after the call. `simp only [↓readPut, cached] at result`
   makes no progress there and has to go or change. The next step restarts the run at the memory
   behind the load with `Now.own_run_more`, and its use here has not been checked. Then apply
   `leads_joinBody` with the inputs `S.keep last N` and the ranges
   `ks := fastLocks S (u 10) ++ cs'`, and carry the facts back to the old start with
   `Returned.live`, `Returned.kept` and `Fresh.living`. `BtcdRepeatLoad.lean` is the pattern.
2. A step for 0x2fc172 to 0x2fc196 with BIP30. `leads_repeatAll` may load coins too, so it needs
   the same restart.
3. The entry, 0x2fc0d0 to 0x2fc172, with two calls of `memequal`. The plan is to assume that the
   block is not the genesis block and that the view has the hash of the parent, as the contract
   `CoinLibrary.check` does. Then the two error returns at 0x2fc24e and 0x2fc20c are not reached.

Facts for these steps, with `x` the stack pointer of the caller:

- The frame has 232 bytes, so the stack pointer is `x - 232` (`18446744073709551384`).
- `CheckGiven` assumes that no function changes the height in the btcutil.Block and the pointer to
  the cache.
- `JoinDone` also says now that the function may write the coins it returns (`Able`).

## Next

1. Finish the start of `checkConnectBlock` as above, and add the theorem for the whole function to
   `Tests/AxiomAudit.lean`.
2. Prove `utxoCache.fetchEntries` (0x2f4c78, closure 0x2f51b8) and `mapSlice.put` (0x2f4488,
   deferred call 0x2f4698).
3. Prove `connectBlock` (0x2def70, closures 0x2df3b8, 0x2df308 and 0x2df2c0, deferred call
   0x2df390). It uses `updateWithUtxoFlush` (0x2f5f18).
4. Run the joined theorem on an example with a whole block. This needs more images in the shared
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
- `AcceptParts.lean` (line 151), `BtcdNextTarget.lean` (lines 141 and 256) and
  `BtcdTestNetDifficulty.lean` (lines 141, 176 and 183) fail on the new pin too. They came up as
  imports of `GivenMore.lean`, and this part does not use them.
- There was no full build of `BtcLean.lean` on this branch after the move. Of the 1986 modules
  under `RV64/Chain` that it imports, 1179 had no build output here, so other failures are
  possible.
