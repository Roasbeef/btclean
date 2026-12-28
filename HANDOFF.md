# Handoff: block validation in Core's RV64 binary

The work is paused at this checkpoint (2026-12-28).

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
`lake build` does not check them. The Lean files have no
`sorry`. The theorem for the function does not exist
yet.

| File | State |
| --- | --- |
| `DrivePlace`, `DriveModel`, `DriveReady`, `DriveReads` | definitions |
| `DriveCalls` | what the loop assumes about each function that it calls |
| `DriveSaved`, `DriveStayed` | the stack frame and what calls leave alone |
| `DriveDrop` | `leads_dropRecord`: one reference to a block goes back |
| `DriveRecords` | `leads_dropRecords`: the walk over all records (642 to 670) |
| `DriveReports` | `leads_reportRecords`: the calls of `BlockConnected` for each record (586 to 634) |
| `DriveWipe` | `leads_wipeRecords`: the release when the inner loop stops early (1058 to 1076) |
| `DriveFail` | `leads_failRecords`: the release after an error of the step (2004 to 2022) |
| `DriveRun` | what both loops keep, with `DriveRun.since` for steps inside the function and `DriveRun.call` for calls |
| `DriveList` | `leads_newList`: the start of an inner round (350 to 388) |
| `DriveSearch` | `leads_search`: the search for a candidate and the test for the tip (388 to 418, or out at 1054) |
| `DriveHashes` | facts for the comparison of the two hashes. The theorem (418 to 480) is unfinished and stands in `DriveHashes.unfinished.txt` |

These five targets cover all of them, and `lake build` accepts them without warnings:
`DriveReports`, `DriveFail`, `DriveList`, `DriveSearch` and `DriveHashes`, each with the prefix
`BtcLean.Impl.ISA.RV64.Chain.Drive.` in front. `lake lint`, the module audit and
`Tests/AxiomAudit.lean` do not cover them yet.

## Next

The function starts at `0x2ec29c`. Offsets are from there, in bytes.

1. The step, from 418 to 542: first finish `leads_hashes` in `DriveHashes.unfinished.txt`, which
   says at its top what is left. Then the call of the step, the flag for a failed block, the new tip, and the empty record at the end of the
   list. After an error of the step, `leads_failRecords` and the `delete` at 2022.
2. The rest of an inner round: `leads_reportRecords`, then `leads_dropRecords` or
   `leads_wipeRecords`, the `delete` of the list and the comparison with the first tip. Then
   induction on `DriveModel.rank`, which falls in each step.
3. The code after the inner loop (738 to 920) with the reports, and the outer loop from 200. Its
   rank falls too, since each round that goes on has made a step.
4. The entry (0 to 198) and the return (from 1114).
5. Imports in `BtcLean.lean`, `Tests/AxiomAudit.lean`, a row in `docs/block-validation.md`.

`omega` hangs on goals with `2 ^ 64` next to `24 * n < 2 ^ 32`. Clear the bound first, as in
`last_record` in `DriveRecords`.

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
  that is [#77](https://github.com/Roasbeef/btclean/issues/77), together with the fields of `DriveCalls`.
* `leads_activateStep`, `leads_connectTip`, `leads_disconnectTip`: the fields of `StepCalls`,
  `TipCalls` and the other structures that they name.
