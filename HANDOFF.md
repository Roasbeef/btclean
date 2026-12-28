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
| `connectBestChain`, if the blocks of the chosen chain connect | `leads_connectBest` in `BtcdConnectWhole.lean` |
| `maybeAcceptBlock`, with the same condition | `leads_blockAccept` in `BtcdBlockAccept.lean` |

`Model/RunsContext.lean` and `Model/RunsHeaderChoice.lean` show that the conditions of the
header theorems can hold. The other theorems have no such model on the new pin yet.

`leads_connectBest` and `leads_blockAccept` have the premise `connects`: if the chain of the new
block has more work than the best one, then `checkConnectBlock` accepts all of its blocks. If it
refuses one, then btcd now calls `resetBestHeaderIfInvalid`, which has no proof.
`leads_bestCheck` in `BtcdConnectCheck.lean` goes up to this call for a block on top of the best
chain.

## Proved on the old pin only

The old pin is btcd `4024e569`. Commit `971d0d01a` is the last one with these proofs intact:
`leads_processBlock` (if no orphan waits for the
block), `leads_orphans`, and the models `runs_connectBest`, `runs_blockAccept` and
`runs_processBlock`.

## Unfinished

`Unfinished.lean` imports the modules that wait for the new pin. `BtcLean.lean` does not
import them and `Tests/AxiomAudit.lean` does not list their theorems. To see what is left, run
`lake build BtcLean.Impl.ISA.RV64.Chain.Unfinished`. When a module builds, move its import
back to `BtcLean.lean`. The audit lines to restore are the three models above,
`leads_processBlock` and `leads_orphans`.

| Module | What is left |
| --- | --- |
| `BtcdOrphansNone`, `BtcdOrphan*` | `processOrphans` has a new loop, see below. The frame grew from `0xe0` to `0xf8` bytes. |
| `BtcdProcess*` | `ProcessBlock`: most parts are on the new code, see the next section. |
| `Model/JoinGiven` | The model needs the pointer to the chain parameters and a nil signet challenge. |

## `ProcessBlock`, half done

All offsets, the frame (`0xd8` bytes, before `0x120`) and the local variables are those of the new
binary. The function now copies its flags to `sp + 60`, so `ProcessSlots.flags` is that copy and
`ProcessRun.flag` stores it. The premise `connects` is in `leads_processAccept`,
`leads_processBody` and `leads_processBlock`.

These modules build on the new code: `ProcessParts`, `ProcessExit`, `ProcessSlots`, `ProcessRun`,
`ProcessState`, `ProcessStop`, `ProcessEnds`, `ProcessAsk`, `ProcessSanity`, `ProcessOrphan`,
`ProcessAccept`, `BtcdProcessLogs`, `BtcdProcessErrors`, `BtcdProcessReturn`, `BtcdProcessPool`,
`BtcdProcessSanity`, `BtcdProcessParent` and `BtcdProcessOrphan`.

These are left:

* `BtcdProcessKnown`: line 66 rewrites the wrong form of the branch on `BFFastAdd`. It may also
  need the import of `SetGrow` or of the module with `clip_four`.
* `BtcdProcessStart`: line 149 still has to show the value of the local variables behind the call
  for the hash.
* `BtcdOrphansNone`: this belongs to `processOrphans`. `BtcdProcessDone` and `BtcdProcessAccept`
  wait for it.
* `BtcdProcessBlock`: it has to pass the new argument `start.flags` to `leads_processBody`, take the
  slots out of the pair `start.slots`, and pass `connects` with `old known`. No one has built it
  or `BtcdProcessBody` yet.
* `Model/RunsProcessBlock`: `ProcessOutcome.joined` has no error any more.

What changed in btcd:

* `connectBestChain` calls `resetBestHeaderIfInvalid` after a refused block, at three places.
  It marks the descendants of invalid blocks as invalid and can move the header chain back.
* `processOrphans` clears `BFFastAdd`. If a block breaks a rule, it keeps the first error,
  goes on with the other orphans, and returns that error at the end.
* `maybeAcceptBlockHeader` does not check or save a header again that it already knows.
* `verifyReorganizationValidity` checks the signature of signet blocks.

## Next steps

1. Finish `ProcessBlock`, see above.
2. `processOrphans` with the new loop.
3. Join `leads_orphans` into `leads_processBlock`, with a model.
4. Prove `resetBestHeaderIfInvalid` itself. There is no GitHub issue for it yet.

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

A full `lake build`, the axiom audit and `lake exe module-audit` have not run since the move to
the new pin. `wip/project-thread-r1lk21` is merged up to `061eba2af`, with its proof of
`checkBlockContext`. The handoff of that branch is in its own `HANDOFF.md`.

These modules don't build here and belong to other branches: `BtcdJoinFlags`, `BtcdJoinErrors`,
`BtcdJoinRules`, `BtcdNeedAdd`, `BtcdInputCheck` and `BtcdRepeatNeeded` for `checkConnectBlock`,
and `Model/RunsBlockContext`.
