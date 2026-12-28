# Handoff: block connection and coins on RV64

Branch `wip/project-thread-nfyirm`. All paths are under
`BtcLean/Impl/ISA/RV64/Chain/`. The code is Core v28.0 compiled for RV64. There is no `sorry`
and no new axiom. Unfinished parts are not yet written, so no unfinished file is in the build.

## Proved

- `CheckTxInputs` (`leads_checkTxInputs`), sequence locks, sigop cost and `UpdateCoins`.
- The coin cache with Core's memory layout: `FetchCoin`, `SpendCoin`, `AddCoin`, `GetCoin`,
  `HaveCoin`. `Coins/Table/CacheCalls.lean` shows that it meets the contracts `FetchesCoins`,
  `AccessesCoins`, `SpendsCoins` and `AddsCoins`.
- `ConnectBlock`: `connectBlockDecides` (`Connect/Decides.lean`) covers accept and reject. Its
  callees are premises, in `ConnectTools`, `StoreTools` and `RejectTools`.
- `CheckInputScripts`, in pieces that are each proved, in `Scripts/`:
  `leads_scriptStart`, `leads_scriptKey`, `leads_scriptLookup`, `leads_scriptHit`,
  `leads_spentReserve`, `leads_spentLoop`, `preparesData`, `leads_spentPrepare`,
  `leads_scriptChecks`, `leads_scriptRefuse`, `leads_scriptStore`, `leads_scriptReturn`.

## Half done

There is no theorem yet that joins these pieces. `ChecksScripts` (`Connect/ScriptSite.lean`) is
therefore still a premise of `ConnectBlock`.

## Next

1. Prove `ChecksScripts V K lib flags m` in a new `Scripts/ScriptDecides.lean`. The chain is
   start, key, lookup. On a cache hit: hit, return. On a miss: reserve, fill loop, hashes,
   check loop. Then refuse or store, then return.
2. In the success case the spent-output list is `outputRanges b outs`. After a cache hit it is
   empty, and the three words at `r 16 + 264` are zero.
3. The script cache key at `r 2 - 608` is carried through the fill loop as a `Copy` fact.
4. Use the new theorem for the `scripts` field of `ConnectTools`.
5. Register it in `Tests/AxiomAudit.lean`.

## Assumed or open

- `RunsCheck` (`Scripts/RunsCheck.lean`): what `CScriptCheck::operator()` does. It should be
  discharged from the script proofs in `RV64/CoreEverySpendLinked.lean`.
- `RunsInsert` (`Scripts/RunsInsert.lean`): the insert into the script cache.
- `messageLibrary` (`Scripts/MessageCalls.lean`): `ScriptErrorString` and `tinyformat::format`.
- The library contracts for the heap, hashing, comparison, atomics and text functions.
- The rules of the script cache: what `K.holds` gives, and that a cached key stands for scripts
  that pass. The final theorem needs these as one premise.
- `ChecksInputs` (`CheckInputs/CheckSite.lean`), the contract `ConnectBlock` uses for
  `CheckTxInputs`, has no proof. `leads_checkTxInputs` stops in front of the code that writes a
  rejection.
- The memory budget of the whole call (`K.need`) and the size limits of the block (`BlockFit`).

## Checks

Each changed module builds. A full `lake build`, `lake build Tests` with the axiom audit, lint
and the module audit have not been run on this branch.
