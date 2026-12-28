# Handoff: block validation in Core's RV64 binary

Branch `wip/project-thread-3gtg43`. Core v28.0, `bitcoind` for RV64.

## Proved

These are in the build. `lake build`, `lake build Tests`, `lake lint` and `lake exe module-audit`
passed at `e188e4c01`. `docs/block-validation.md` has the full table.

| Function | Theorem |
| --- | --- |
| `FindMostWorkChain` | `leads_findMostWork` |
| `ActivateBestChainStep` | `leads_activateStep` |
| `ConnectTip`, `DisconnectTip` | `leads_connectTip`, `leads_disconnectTip` |
| `ReceivedBlockTransactions` | `leads_receivedBlockTransactions` |
| `InvalidChainFound` | `leads_invalidChain` |

The merging thread was told that `e188e4c01` is ready. `git merge-tree` showed no text conflicts with
`wip/project-thread-8lwdzw` at `f55c6e6d8`. Nobody has built the combined tree.

## Half done: `ActivateBestChain`

The files are in `BtcLean/Impl/ISA/RV64/Chain/Drive`. `BtcLean.lean` does not import them, so
`lake build` does not check them. They have no `sorry`. The theorem for the function does not exist
yet.

| File | State |
| --- | --- |
| `DrivePlace`, `DriveModel`, `DriveReady`, `DriveReads` | definitions, accepted by Lean |
| `DriveCalls` | what the loop assumes about each function that it calls, accepted by Lean |
| `DriveSaved`, `DriveStayed` | the stack frame and what calls leave alone, accepted by Lean |
| `DriveDrop` | `leads_dropRecord`, giving one block reference back, accepted by Lean |
| `DriveRecords` | `leads_dropRecords`, the walk over all records. **Not accepted**: the last check ran for more than nine minutes and was stopped |

"Accepted" means that each file was checked on its own with `lean`. The linter, the module audit and
the axiom audit have not run on them, and some lines are longer than 100 characters.

## Next

The function starts at `0x2ec29c`. Offsets are from there, in bytes.

1. Finish `DriveRecords` (642 to 670). The version before the case split after the first record took
   about 5 seconds, so the slow step is in the last block, after `rv_run code1 670`. I have not
   found out which one it is. Put `sorry` into the two cases in turn.
2. The other release loop, with `_M_release` and `delete` (1058 to 1092), for the exits of the
   inner loop.
3. The calls of `BlockConnected` for each record (584 to 634).
4. One round of the inner loop from 350: a new list, the search if S6 is zero, the test for the tip,
   the step, 3, then 1 or 2, and the comparison with the first tip. Then induction on
   `DriveModel.rank`, which falls in each step.
5. The code after the inner loop (738 to 920) with the reports, and the outer loop from 200. Its
   rank falls too, since each round that goes on has made a step.
6. The entry (0 to 198) and the return (from 1114).
7. Imports in `BtcLean.lean`, `Tests/AxiomAudit.lean`, a row in `docs/block-validation.md`.

At the head of the inner loop S6 is zero or `best`, and after a step the word at SP+32 is `tip`.
The planned result: if the function returns one, the tip is the candidate that the last search
chose, or there is no candidate, or the chain state is off, or the node was asked to stop.

## Assumed

* `ActivateBestChain`: every field of `DriveCalls`. The step and the search are among them, and
  their proofs are not joined to it: [#75](https://github.com/Roasbeef/btclean/issues/75). Progress
  of each step (`rank`) is assumed too. Nobody has shown that the fields can hold together.
* `ActivateBestChain`, planned premises: the chain state is on at the entry, threads are on, and
  taking a lock succeeds. The code for C++ exceptions is left out.
* `leads_receivedBlockTransactions`: nobody has shown that its premises can hold together:
  [#74](https://github.com/Roasbeef/btclean/issues/74). An earlier version had a premise that could
  never hold, so this check matters.
* `leads_invalidChain`: `noteLibrary` describes the log functions and `CheckForkWarningConditions`.
  They have no proofs here. Its premises have not been checked for the problem of #74 either, and
  that has no issue yet.
* `leads_activateStep`, `leads_connectTip`, `leads_disconnectTip`: the fields of `StepCalls`,
  `TipCalls` and the other structures that they name.
