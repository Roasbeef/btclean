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
| the setup and the loop over the transactions in `checkConnectBlock` | `leads_checkSetup`, `leads_checkLoop` |
| the subsidy check behind that loop | `leads_checkAmount` |

## Half done: `checkConnectBlock` on x86-64

The setup, the loop over the transactions and the subsidy check are proved, from `0x7cc9f2` to the
call of `canFastAdd` at `0x7cce28` (`BtcdCheckConnectSetup.lean`, `BtcdCheckConnectLoop.lean`,
`BtcdCheckConnectAmount.lean`). There is no statement or proof of the whole function yet.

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

### The unfinished file

`BtcdCheckConnectScripts.lean` covers `0x7cd060` to the return. `BtcLean.lean` does not import it.
It elaborates with `sorry`.

- `leads_checkCopy` (from `0x7cd08e`, the copy of the node hash and the return) is complete.
- `leads_checkScripts`: the path without the call of `checkBlockScripts` is done. In the other
  path `leads_renew` is applied to the call. The goals `ready_pool` leaves open, the other side
  goals of `leads_renew` and the run behind the call are `sorry`.

## Next

1. Finish `BtcdCheckConnectScripts.lean`, then prove the part from `0x7cce28` to `0x7cd060`:
   `canFastAdd` (`leads_btcdCanFastAdd`), the bit 4 test of the flags, `CalcPastMedianTime`
   (`leads_medianTime`) and the loop over `calcSequenceLock` (`leads_calcLock`). The result can
   be `Verdict` on RAX, because every rule error returns the RuleError table.
2. Compose the setup with the loop, and then the front part (hash checks, BIP30, `fetchInputUtxos`).

The RV64 version of the same work is on `origin/wip/project-thread-rx6vlg`. At `a7c3169c3` that
branch's session reports that `leads_joinBody` (`BtcdJoinBody.lean`) covers `blockScriptFlags` to
the return, with the skipped scripts stated as `FastAddable`. That was not checked from here.

## Assumed

- The library records: runtime, tokenizer, maps, hashes, messages, errors, sort, deployment
  states, index and block functions. Each field stands for a proof of machine code that does not
  exist yet.
- `checkBlockScripts` (`0x7bcc80`) has no proof. `X86/Chain/ScriptStates.lean` states the
  assumption about it (`ScriptStates`). No proof uses it yet except the unfinished file.

## Open and not checked

- A full `lake build` has not been run on this branch, and `lake lint` and
  `Tests/AxiomAudit.lean` have not been run either. Expect `lake build` to fail on the modules
  listed below.
- The merge of `rx6vlg` at `222159b8b` took a tree in the middle of a redo: the RV64 join
  modules from the loop on do not build here. Later commits there fix them.
- Other modules were failing before that merge: `X86/Chain/BtcdContextErrors`,
  `X86/Chain/BtcdNextTarget`, `RV64/Chain/ContextParts`, `RV64/Chain/BtcdTestNetDifficulty` and
  `RV64/Chain/BtcdNextTarget`. Fixes are on `origin/wip/project-thread-ef8yb3`, not merged here.
- This branch does not have the latest `master` (30 commits behind on 2026-12-28).
