# Handoff: block validation proofs on x86-64

Branch `wip/project-thread-7kki5w`. `docs/block-validation.md` has the theorem tables.

## Proved

- The x86-64 instruction rules and symbolic execution tactics.
- Core: the header functions, the header table, `AcceptBlockHeader`, chain selection,
  `ActivateBestChainStep` and `DisconnectTip` (`disconnect_removes` in
  `X86/Chain/Tip/Disconnect.lean`, with a clean axiom audit and lint).
- btcd, on the old version: the header functions, the header chain theorem and the three
  reorganize functions.
- Core `ConnectTip`, stage by stage, in `X86/Chain/Tip/Apply*.lean`: from the entry to the answer of
  `ConnectBlock`; the whole path after a block fits (`leads_applyFit`); and on the path of a rejected
  block, marking the entry (`leads_applyMark`), the reason (`leads_applyReason`) and the test for a
  log (`leads_applyLogger`).

`X86` above is `BtcLean/Impl/ISA/X86`.

## Half done

- `X86/Chain/Tip/ApplyStream.lean` (the log message, offsets 706 to 956). It is not imported. It has
  a `sorry` and one failing step, which its header describes.

## Not checked

The `ConnectTip` modules were each built alone. They have had no lint, no `lake exe module-audit`,
no axiom audit, and no row in `docs/block-validation.md`. The whole library and `Tests` have not
been built since the block validation branch was merged in.

## Next

1. Finish `ApplyStream`: call the format function (`LogCalls.prints`), then `str` (`copies`).
2. Port from `RV64/Chain/Tip`: `ApplyDrop` (956 to 1189), `ApplyWrite` (to 1281), `ApplyDiscard`
   (to 1301), `ApplyGiveUp` (to the return), then `ApplyUnfit` from offset 520.
3. Join the stages into one theorem for `ConnectTip` that gives the `connects` field of
   `X86/Chain/Step/StepCalls.lean`.
4. Register it in `Tests/AxiomAudit.lean` and the docs, then lint and audit.
5. btcd moved to 45552f56. Merge `wip/project-thread-ef8yb3`, and take 0e3d5023d and 4f0dbba1a from
   `wip/project-thread-r1lk21` (the x86-64 header context and difficulty proofs, already moved).
   Then move the x86-64 header accept, `connectBestChain`, reorganize, `processOrphans` and
   `ProcessBlock` proofs. Other work named "Move btcd proofs onto latest master" may overlap: check
   it first.

## Assumed

- The calls that `ConnectTip` and `DisconnectTip` make: `ApplyCalls`, `TipCalls`, `LogCalls` and
  `UndoCalls`. They are statements about functions of the binary and have no proof.
- Constants and the host: `LogWords`, `TipHost` (the program has more than one thread).
- The entry conditions in `ApplyEntry` and `UndoEntry`, and what `BlankBlock` states.
- Other files with stated assumptions: `X86/Chain/Active/MutexLibrary.lean`,
  `X86/Chain/Go/Deployment.lean`.
