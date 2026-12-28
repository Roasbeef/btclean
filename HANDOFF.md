# Handoff: block parsing in the binaries

Branch `wip/project-thread-gnyzzs`. The goal is to prove that the machine code of Bitcoin Core and
btcd that parses blocks and transactions agrees with the Lean codecs, on RV64 and x86-64.

## Proved

| Binary | Where (under `BtcLean/Impl/ISA/`) | Headline theorem |
|---|---|---|
| Core, RV64 | `RV64/Parse/` | `leads_readBlock` |
| btcd, RV64 | `RV64/Decode/` | `leads_blockDecode`, `leads_validBlock` |
| Core, x86-64 | `X86/Parse/` | `leads_readBlock` |

These three are imported, documented and audited. Each has a model that meets the assumptions.

On btcd x86-64 (`X86/BtcdDecode/`) these are proved: the byte buffer, the full read, the error
comparison, `ReadVarIntBuf`, the outpoint, the block header, the script memory functions,
`readScriptBuf`, `readTxInBuf`, `readTxOutBuf`, and the transaction reader up to the number of
inputs (`leads_txOpen`, `leads_txVersion`).

**None of `X86/BtcdDecode/` is imported in `BtcLean.lean` yet.** It also has no README and no
entries in `Tests/AxiomAudit.lean`. Module audit, lint and a build of all modules together have
not run for it. Each module was built on its own.

## Half done

`X86/BtcdDecode/TxFlag.lean` has one `sorry`, in `txError_flag` (the bad witness flag error).
`leads_txFlag` is otherwise proved. A comment at the `sorry` has the attempt so far. Follow
`scriptError_large` in `ScriptErrors.lean` (`sprintf`, `newobject`, barrier join, return).

## Next

1. Finish `txError_flag`.
2. The rest of the transaction reader, following `RV64/Decode/`: the input loop, the output count
   and loop, the witness stacks and items, the superfluous witness check, the lock time, the loops
   that copy the scripts, then `TxBody` and `TxDecode`.
3. `BlockDecode` with its deferred return of the buffer, `ValidBlock`, and the model example.
4. Imports, README, axiom audit, rows in `docs/block-validation.md`, module audit, lint, full
   build, `lake test`.
5. Move the btcd addresses (both processors) to the new btcd pin. Do not edit them by hand. The re-pin branch
   `wip/project-thread-ef8yb3` translates this branch with `scripts/branch.sh`.

The disassembly offsets used so far, from the start of `MsgTx.btcDecode` at `0x76b180`: 197 is
after the buffer reset, 315 after the input count, 442 the bad flag block, 751 after the flag.

## Assumed

On btcd (both processors) the theorems assume:

* contracts for the Go runtime, `fmt.Sprintf`, the pools of the package `sync` and the channels.
  See `DecodeLibrary.lean` and `ScriptPools.lean`. Their code is not in the checked images.
* a reader that is a `*bytes.Buffer` with at most 4,000,000 bytes, and the witness encoding.
* a heap with enough room, and the values that global variables have at the start of the program.

For Core's x86-64 assumptions see `X86/Parse/README.md`.

btcd differs from Core on a transaction without inputs: btcd returns an error where Core may read
it. No block that passes `CheckBlock` has one.

## Known

`lake exe runLinter` reports one older error in `RV64/Chain/TxReject.lean:131`, not from this work.
