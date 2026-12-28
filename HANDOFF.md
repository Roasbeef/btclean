# Handoff: block connection and coins on RV64

Branch `wip/project-thread-nfyirm`. All paths are under
`BtcLean/Impl/ISA/RV64/Chain/`. The code is Core v28.0 compiled for RV64. There is no `sorry`
and no new axiom. No unfinished file is in the branch.

## Proved

- `CheckTxInputs` (`leads_checkTxInputs`), sequence locks, sigop cost and `UpdateCoins`.
- The coin cache with Core's memory layout: `FetchCoin`, `SpendCoin`, `AddCoin`, `GetCoin`,
  `HaveCoin`. `Coins/Table/CacheCalls.lean` shows that it meets the contracts `FetchesCoins`,
  `AccessesCoins`, `SpendsCoins` and `AddsCoins`.
- `ConnectBlock`: `connectBlockDecides` (`Connect/Decides.lean`) covers accept and reject. Its
  callees are premises, in `ConnectTools`, `StoreTools` and `RejectTools`.
- `CheckInputScripts`: `leads_checkInputScripts` and `checksScripts` (`Scripts/ScriptDecides.lean`)
  prove the contract `ChecksScripts` under the assumptions below.
- The join: `ConnectTools.of_scripts` (`Connect/ScriptTools.lean`) builds the tools of
  `ConnectBlock` without assuming `ChecksScripts`.

The contract `ScriptBack` (`Connect/ScriptSite.lean`) changed for this. It said that the blocks of a
refusal message were not in use at the call. That cannot be proven, because the coin view can return
memory during the call. It now says that they were not in use in a later memory in which all bytes of
the caller outside the view were still in use.

## Assumed or open

- `RunsCheck` (`Scripts/RunsCheck.lean`): what `CScriptCheck::operator()` does. It should be
  discharged from the script proofs in `RV64/CoreEverySpendLinked.lean`.
- `RunsInsert` (`Scripts/RunsInsert.lean`): the insert into the script cache.
- `messageLibrary` (`Scripts/MessageCalls.lean`): `ScriptErrorString` and `tinyformat::format`.
- The library contracts for the heap, hashing, comparison, atomics and text functions.
- `ScriptCacheRules` (`Scripts/ScriptCacheRules.lean`): what the script cache holds, and that a
  cached key stands for scripts that pass.
- That the coins in the view have scripts of at most 10,000 bytes (`ShortCoins`).
- `ChecksInputs` (`CheckInputs/CheckSite.lean`), the contract `ConnectBlock` uses for
  `CheckTxInputs`, has no proof. `leads_checkTxInputs` stops in front of the code that writes a
  rejection.
- The memory budget: `K.need` covers `scriptsRoom`, and the size limits of the block (`BlockFit`).

## Checks

Each changed module builds. A full `lake build`, `lake build Tests` with the axiom audit, lint
and the module audit have not been run on this branch.
