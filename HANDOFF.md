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
- `DisconnectBlock` (code at `0x3f7300`) from offset 285 to 682, that is all of its loops:
  `leads_txs` in `Disconnect/TxLoop.lean`. It uses `leads_txHead`, `leads_removeOutputs` and
  `leads_restoreInputs`.

## Half done: `DisconnectBlock`

There is no theorem about the whole function yet. These parts are missing.

1. The destructor of the undo data, offsets 1065 to 1204. `Disconnect/Freed.lean` is finished. It
   has the state after some blocks were returned. `Disconnect/FreedCalls.lean` is **unfinished**:
   it does not build, has one `sorry`, and is not imported. After it come three steps.
   - The loop over the coins, head at 1113, exit at 1137. `UndoNow.moved` with
     `whole := fun k _ => k < 0` gives `CoinLeft` for every coin. A coin with more than 28
     script bytes left owns a block and is freed. For the others use `Freed.skip`.
   - The loop over the rows, head at 1088, exit at 1171. Offset 1141 deletes the block of a row.
     Row headers come from `UndoNow.headers`.
   - The vector at 1181, then the guard at 1204 and the return.

   Work along `destroyOrder b cap rows = pre ++ rest`. `UndoData.gaps` and `destroyOrder_perm`
   give that the blocks in `rest` are apart from those in `pre`. `V.after` and `V.room_after`
   carry the view over the returned blocks. The RV64 model is `leads_undoDispose` in
   `RV64/Chain/Connect/UndoDispose.lean`.
2. The finish, offsets 682 to 757: load the index from `r4 - 432`, its `pprev` at `+8`, the hash
   pointer there at `+0`, copy 32 bytes to `r4 - 200`, call `SetBestBlock`
   (`leads_setBestBlock`), set the result to 0 and jump to 1065. The state on entry is the
   premise `done` of `leads_txs`.
3. The start, offsets 0 to 285: the prologue, `UndoReadFromDisk` (premise `ReadsUndo`), the test
   `rows + 1 = transactions`, and the two heights 91722 and 91812. At these heights the code
   compares the block hash with a constant and writes a byte at `r4 - 417`. The proofs of the
   loops do not need this byte. The state at 285 has `r1 = vtx.begin`,
   `[r4 - 416] = 16 (n - 1)` and `[r4 - 448] = 24 (n - 1) - 24`, which are the premises of
   `leads_txs` for `i = n - 1`.
4. The theorem: the function returns 0 and the view goes from `views n` to `views 0`. Build
   `TxFacts` from the block, the rows and `disconnectTxs_applyTxsCore`. Then add the row in
   `docs/block-validation.md` and the lines in `Tests/AxiomAudit.lean`, also for `leads_txs`.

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
   `CheckInputScripts`. The precomputed transaction data is proved in `X86/Chain/Scripts` on the
   branch of that work. Its stack is `Owned 16 (r4 - 65544, 65544)`.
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
  the proof. This will be a premise of the `DisconnectBlock` theorem.
- `SpendsCoins`, `AddsCoins`, `FetchesCoins`: premises of the loops. `CacheCalls.lean` proves
  them for the concrete cache.
- `TxFacts`: no output of a transaction is in the set before it, and the undo coins are spendable
  and not at height 0. So the theorem does not cover the two old blocks that repeat a coinbase.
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
