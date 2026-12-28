# Handoff: Core's block connection on x86-64

Branch `wip/project-thread-xp9lxd`. The RV64 side is on `wip/project-thread-nfyirm`.
`DisconnectTip` and `ConnectTip` on x86-64 are on `wip/project-thread-7kki5w`.

## Proved here

Everything that `BtcLean.lean` imports builds without `sorry`. All paths are below
`BtcLean/Impl/ISA/X86/Chain`.

- The coin cache with its hash table: `FetchCoin`, `AccessCoin`, `SpendCoin`, `AddCoin`,
  `GetCoin` (`Coins/Table`). `Coins/Table/CacheCalls.lean` turns them into the form that
  callers assume.
- `AddCoins` and `UpdateCoins` (`Coins`).
- `ApplyTxInUndo` and `SetBestBlock` (`Disconnect`).
- What `DisconnectBlock` does to the coin set, and that it is the inverse of connecting the block
  (`BtcLean/Consensus/DisconnectBlock.lean`, `disconnectTxs_applyTxsCore`).
- Every part of `DisconnectBlock` (code at `0x3f7300`), all in `Disconnect`:
  - `leads_entry` (`Entry.lean`): offset 0 to 105, the prologue and `UndoReadFromDisk`.
  - `leads_sizeCheck` (`SizeCheck.lean`): 105 to 285, the number of rows, and the two heights with
    a repeated coinbase.
  - `leads_txs` (`TxLoop.lean`): 285 to 682, the loops.
  - `leads_finish` (`Finish.lean`): 682 to the return. It sets the best block, destroys the undo
    data (`leads_destroy`) and returns 0.

## Half done: `DisconnectBlock`

The parts are proved, and none of them has a `sorry`. **There is no theorem about the whole
function yet.** Only the module that joins them is missing. No code is left to step through.

1. In `BtcLean/Consensus/DisconnectBlock.lean`, state for each transaction what
   `disconnectTxs_applyTxsCore` proves inside `disconnectTx_applyCore`. If
   `l.mapM view.lookup = some coins`, the keys `l` are distinct, and
   `UtxoSet.FilteredOf view view`, then `coins` is as long as `l`, all its coins are spendable, and
   `(view.spend l).create (l.zip coins).reverse = view`. Also show by induction that
   `blockSpentCoinsCore? height txs = some lists` gives `txs[i].inputCoins?` of the set
   `old.applyTxsCore height (txs.take i)` as `lists[i]`.
2. Build `TxFacts` with `views i := old.applyTxsCore height (txs.take i)`. The pointers come from
   `TxsAt (user p) (block + 80) txs m₀` with `Rows.at` and `TxRefAt.target`. The rows come from
   `rows.map (fun row => row.coins.map Prod.fst) = spent` of `leads_entry`, where `spent` leaves
   out the empty list of the coinbase. `TxFacts.spent` also needs that no spent coin has height 0.
   Take that as a premise.
3. Chain `leads_entry`, `leads_sizeCheck`, `leads_txs` for `i = rows.length`, and `leads_finish`.
   `UndoData.now` gives the `UndoNow` that `leads_sizeCheck` takes, with
   `whole := fun k _ => k < rows.length`. The room is `cost` of `ReadsUndo` plus
   `disconnectWork V.cost txs`. The result: the function returns 0, the view goes from
   `old.applyTxsCore height txs` to `old`, and its best block is the previous block.
4. Add the row in `docs/block-validation.md` and the lines in `Tests/AxiomAudit.lean`.

Frame, with `r4` the stack pointer on entry: `rbp = r4 - 8`, `rsp = r4 - 456`, undo vector at
`r4 - 392`, block at `r4 - 440`, index at `r4 - 432`, view at `r4 - 408`, guard at `r4 - 64`.
`Locals` in `Disconnect/Locals.lean` has these facts.

## Not started

- `ConnectBlock` on x86-64 (code at `0x417840`).
- Example states that satisfy the premises of the x86-64 theorems.

## How to port `ConnectBlock` from RV64

The code is `CoreConnectAMD64.image .connectBlock` in
`BtcLean/Impl/ISA/BlockImages/CoreConnectAMD64.lean`. The RV64 proof has about 140 modules in
`BtcLean/Impl/ISA/RV64/Chain/Connect`. It was still growing on its branch when this was written, so
read that branch first.

1. Reuse what does not depend on the machine: `BtcLean/Consensus/ConnectBlock.lean`,
   `ConnectSteps.lean`, `ConnectBlockFast.lean`, and the object predicates of `RV64/Chain`. Use
   them with the permissions `user p`. `Outcomes.lean` and `Decides.lean` state the results.
2. Callees with an x86-64 theorem: `GetTransactionSigOpCost`, `CheckTxInputs`, `GetValueOut`,
   `CalculateSequenceLocks`, `SequenceLocks`, `UpdateCoins`, `SetBestBlock`. No x86-64 theorem was
   found for `GetBlockScriptFlags`, `IsBIP30Repeat`, `EvaluateSequenceLocks` and
   `CheckInputScripts`. The precomputed transaction data is proved (`preparesData`) in `X86/Chain/Scripts` on
   `wip/project-thread-l02pll`. Its stack is `Owned 16 (r4 - 65544, 65544)`.
3. Go through the function in the order of the RV64 modules: `Early*` (before the loop),
   `StartFrame` and `RunStart` (loop entry), `Run*` (one round, up to `runLoop`), `End*` (coinbase
   amount, undo data, best block), `Reject*` (the four rejections), `UndoDispose` (the destructor).
4. Redo the frame first. Offsets, saved registers and spilled values differ from RV64. State it as
   `Locals`, `Walk` and `Ground` do for `DisconnectBlock`. `Walk` works for any caller of a coin
   view, and `Freed` for the destructor.
5. Write one module for each stretch of code between two calls. The table in
   `docs/block-validation.md`, "How to prove one function on x86-64", maps the tactics.

## What the theorems assume

- `Host` and `heapLibrary`: the C library, `operator new` and `operator delete`.
- `ReadsUndo`: `UndoReadFromDisk` returns the undo data of the block. The file system is outside
  the proof. `leads_entry` takes it as a premise.
- `SpendsCoins`, `AddsCoins`, `FetchesCoins`: premises of the loops. `CacheCalls.lean` proves
  them for the concrete cache.
- `TxFacts`: no output of a transaction is in the set before it, and the undo coins are spendable
  and not at height 0. So the theorem does not cover the two old blocks that repeat a coinbase.
- `BestCell`: the view keeps the hash of its best block at offset 17, and its coins do not depend
  on this hash. Not proved for the concrete cache yet. `CacheHolds` is the place to start.
- `UndoCalls.undoes` on `wip/project-thread-7kki5w` assumes `DisconnectBlock` in terms of the
  layers of that proof. The step from the theorem here to that assumption is open.

## Tools

The scripts of this work are in `scripts/x86-chain`. They expect the repository in
`/home/user/btclean` and copies of themselves in `/tmp`.

- `checks.sh <modules> -- <theorems>` runs the module audit, the axiom check, the line lengths and
  the duplicate names. Paths of modules are relative to `BtcLean.Impl.ISA.X86.Chain`.
- `land.py` adds new modules to `BtcLean.lean`, `deps.py` lists the modules to rebuild, `err.py`
  shortens the build output in `/tmp/b.out`.
- `dis.sh <address> <size>` disassembles the pinned `bitcoind`, expected at `/tmp/x86/bitcoind`.

Run one `lake build` at a time. Three things make a proof hang: `rfl` on large register updates
(use `simp only [↓readPut]`), `bv_omega` in a large context (use a small private lemma), and
`Nat.mod_eq_of_lt (by omega)` without its argument.
