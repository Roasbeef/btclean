# Handoff: btcd's headers and chain selection on RV64

Branch `wip/project-thread-bb2339`, December 28, 2026 (UTC). The branch covers header
acceptance, the reorganization, `connectBestChain`, `maybeAcceptBlock`, `processOrphans`
and `ProcessBlock` in the RV64 binary of btcd. All paths below are in
`BtcLean/Impl/ISA/RV64/Chain/` unless they say otherwise.

## Proved on the new pin

The pin is btcd `45552f56` with Go 1.26.12.

| Function | Theorem |
| --- | --- |
| `CheckBlockHeaderContext` | `leads_headerContext` in `BtcdHeaderContext.lean` |
| `calcNextRequiredDifficulty` | `BtcdNextDifficulty.lean`, `BtcdTestNetDifficulty.lean` |
| `maybeAcceptBlockHeader` | `leads_acceptHeader` in `BtcdAcceptHeader.lean` |
| The header chain has the most work | `leads_headerChoice` in `BtcdHeaderChoice.lean` |
| `verifyReorganizationValidity` | `leads_verify` in `BtcdVerifyWhole.lean` |
| `reorganizeChain` | `leads_reorganize` in `BtcdSwitchWhole.lean` |

`Model/RunsContext.lean` and `Model/RunsHeaderChoice.lean` show that the conditions of the
header theorems can hold. `leads_verify` and `leads_reorganize` have no such model of their own.

## Proved on the old pin only

The old pin is btcd `4024e569`. Commit `971d0d01a` is the last one with these proofs intact:
`leads_connectBest`, `leads_blockAccept`, `leads_processBlock` (if no orphan waits for the
block), `leads_orphans`, and the models `runs_connectBest`, `runs_blockAccept` and
`runs_processBlock`.

## Unfinished

`Unfinished.lean` imports the 65 modules that wait for the new pin. `BtcLean.lean` does not
import them and `Tests/AxiomAudit.lean` does not list their theorems. To see what is left, run
`lake build BtcLean.Impl.ISA.RV64.Chain.Unfinished`. When a module builds, move its import
back to `BtcLean.lean`. The eight audit lines to restore are the three models above and
`leads_joinWhole`, `leads_connectBest`, `leads_blockAccept`, `leads_processBlock` and
`leads_orphans`.

| Module | What is left |
| --- | --- |
| `BtcdConnectCheck` | The refused block. The function now calls `resetBestHeaderIfInvalid` (`0x2e0dd0`) at `0x2e10ce`, before the flush. |
| `BtcdBestEnd` | The same call at `0x2e166a` when `reorganizeChain` returns an error. |
| `BtcdJoinNode` | `maybeAcceptBlock` on the new pin. A type mismatch at line 133. |
| `BtcdOrphansNone`, `BtcdOrphan*` | `processOrphans` has a new loop, see below. The frame grew from `0xe0` to `0xf8` bytes. |
| `ProcessParts`, `ProcessExit`, `BtcdProcess*` | `ProcessBlock`: new offsets, `canFastAdd` runs only with `BFFastAdd`, and the time check against a checkpoint has changed. |
| `Model/JoinGiven` | The model needs the pointer to the chain parameters and a nil signet challenge. |

The offsets in `ConnectParts.lean` and in the other `BtcdConnect*` and `BtcdBest*` modules are
already those of the new pin, and all of these modules but the two above should only wait for
them. The stack sizes of the callers of `reorganizeChain` are updated too.

What changed in btcd:

* `connectBestChain` calls `resetBestHeaderIfInvalid` after a refused block, at three places.
  It marks the descendants of invalid blocks as invalid and can move the header chain back.
* `processOrphans` clears `BFFastAdd`. If a block breaks a rule, it keeps the first error,
  goes on with the other orphans, and returns that error at the end.
* `maybeAcceptBlockHeader` does not check or save a header again that it already knows.
* `verifyReorganizationValidity` checks the signature of signet blocks.

## Next steps

1. `BtcdConnectCheck` and `BtcdBestEnd`: prove a refused block up to the call of
   `resetBestHeaderIfInvalid` and assume nothing about this function. The theorems above get
   an explicit hypothesis that the blocks connect, and their doc-strings say so.
2. Pass this hypothesis on through `BtcdConnectExtend`, `BtcdBestSwitch`, `BtcdConnectOther`,
   `BtcdConnectWhole`, `HoldBest`, `BtcdJoinRest`, `BtcdJoinEnd`, `BtcdJoinWhole` and
   `BtcdBlockAccept`, then through `ProcessBlock`.
3. `BtcdJoinNode`, `processOrphans` with the new loop, and `ProcessBlock`.
4. Join `leads_orphans` into `leads_processBlock`, with a model.
5. Merge `wip/project-thread-r1lk21`. It conflicts in `Model/CoinProgram`, `Model/Images`,
   `Model/Library`, `Model/Logging`, `Model/Sets` and `docs/block-validation.md`: both sides
   added constants to the same model. Its commit `47e0cedc7` is already here.
6. Prove `resetBestHeaderIfInvalid` itself.

To move a proof, compare the function in both binaries instruction by instruction, map the
old offsets to the new ones, and check three things: the byte ranges in the `*Parts.lean`
module, the stop offsets of `go_run` (they count from the start of the part), and the
addresses of `hold_meet`, where the two paths of a write barrier meet.

## Assumed

* `checkConnectBlock`, the database, the coin functions, the orphan pool and the runtime's
  maps are contracts (`BestLibs.lean`, `ProcessLibs.lean`). The coin cache has all coins for a
  block that `checkConnectBlock` accepts, and the database can save the block index.
* The chain has no signet challenge (`plain` in `Go/StoreSite.lean`). This is new.
* For `ProcessBlock`: the flags skip no check, there are no checkpoints, and the
  `btcutil.Block` already has its list of transactions.

## Not checked on this branch

A full `lake build` has not run since the move to the new pin. These modules for
`checkConnectBlock` and the block context don't build here. They belong to other branches:
`BtcdChecker`, `BtcdJoinFlags`, `BtcdJoinErrors`, `BtcdJoinRules`, `BtcdNeedAdd`,
`BtcdInputCheck`, `BtcdRepeatNeeded` and `BtcdBlockContextErrors`.
