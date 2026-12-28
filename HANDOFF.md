# Handoff: btcd's block connection on x86-64

Branch `wip/project-thread-hyi53f`. Last updated 2026-12-28.

## Proved (in the build imports)

All for the pinned btcd x86-64 binary, in `BtcLean/Impl/ISA/X86/Chain/`. Each result holds under
the library records and site conditions that its statement lists.

| Function | Theorem |
| --- | --- |
| `GetSigOpCost` | `leads_sigCost` |
| `CheckTransactionInputs` | `leads_checkInputs` |
| `connectTransactions` | `leads_coinConnectAll` |
| `calcSequenceLock` | `leads_calcLock` |
| `checkBIP0030`, `bip0030CheckNeeded` | `leads_repeatAll`, `leads_repeatNeeded` |
| `findInputsToFetch`, `fetchInputUtxos` (redone on the new pin) | `leads_fetchInputs` |
| `blockScriptFlags` | `leads_btcdScriptFlags` |
| `NodeByHeight` | `leads_viewNode` |
| `canFastAdd` | `leads_btcdCanFastAdd` |
| the two calls in the loop of `checkConnectBlock` | `leads_callSigCost`, `leads_callInputs` |

## Half done: `checkConnectBlock` on x86-64

Only the two call lemmas in `CheckConnectCalls.lean` exist. There is no statement or proof of
the function itself yet, and no unfinished Lean file.

The function is at `0x7cc8a0`. Its frame is `push %rbp; sub $0xe0` (`xgo_start 232`).

- Arguments: RAX BlockChain, RBX node, RCX block, RDI view, RSI stxos. With `x` the entry RSP,
  they are stored at `x+8` to `x+40`.
- Order: genesis and parent hash checks, BIP30, `fetchInputUtxos`, then at `0x7cc9f2`
  `blockScriptFlags`, `Transactions`, the loop at `0x7ccb60`, the loop exit at `0x7ccd6b`
  (outputs of the coinbase against subsidy and fees), `canFastAdd`, the sequence locks if bit 4
  of the flags is set, `checkBlockScripts` unless fast add, and the copy of the node hash into
  the view.
- Loop registers: RAX transactions, RBX count, RDX index, CL and SIL the script hash and witness
  flags, EDI flag word, R8 fees, R9 cost. Only the low bytes of RBX (coinbase) and RSI are clean
  on the first call, so `leads_sigCost` now asks for bytes.
- Stack slots below `x`: count `-184`, cost `-176`, fees `-168`, index `-160`, transaction
  `-104`, transactions `-96`, node hash `-80`, view best hash `-112`, flag word `-188`, flag
  bytes `-190` and `-191`, fast add `-189`.
- Chain parameters are at `chain+48`. `SubsidyReductionInterval` is four bytes at offset 148.

## Next

1. State the function from `0x7cc9f2`, after the coins are loaded, like the RV64 version. Follow
   the RV64 rules in `BlockRules/BlockJoin.lean`: `CoinTable.Joins` is now one loop with the
   cost, the input checks and the connect. The RV64 loop is proved on
   `origin/wip/project-thread-rx6vlg` (commit `44ff9d40c`, not merged here). It has a lemma that
   a connect keeps scripts short (`RV64/Chain/ShortConnect.lean`).
2. Prove the loop (`connectTransaction` is called with `leads_callConnect`), then the subsidy
   check, the locks, the scripts and the return. The result can be `Verdict` on RAX, because
   every rule error returns the RuleError table.
3. Compose the front part (hash checks, BIP30, `fetchInputUtxos`).

## Assumed

- The library records: runtime, tokenizer, maps, hashes, messages, errors, sort, deployment
  states, index and block functions. Each field stands for a proof of machine code that does not
  exist yet.
- `checkBlockScripts` (`0x7bcc80`) has no proof. `checkConnectBlock` needs an assumption for it
  on x86-64, like `RV64/Chain/ScriptStates.lean`.

## Open and not checked

- A full `lake build` has not been run on this branch.
- The merge of `rx6vlg` at `222159b8b` took a tree in the middle of a redo: the RV64 join
  modules from the loop on do not build here. Later commits there fix them.
- Other modules were failing before that merge: `X86/Chain/BtcdContextErrors`,
  `X86/Chain/BtcdNextTarget`, `RV64/Chain/ContextParts`, `RV64/Chain/BtcdTestNetDifficulty` and
  `RV64/Chain/BtcdNextTarget`. Fixes are on `origin/wip/project-thread-ef8yb3`, not merged here.
- This branch does not have the latest `master` (30 commits behind on 2026-12-28).
