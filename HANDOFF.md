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
  `ConnectBlock` (`leads_applyOpen`, `leads_applyCached`, `leads_applyNew`, `leads_applyFill`,
  `leads_applyRead`, `leads_applyFetch`, `leads_applyCheck`); the whole path after a block fits, to
  the return (`leads_applyFit`); and the whole path after a block is rejected, to the return
  (`leads_applyUnfit`). These are not yet one theorem.

`X86` above is `BtcLean/Impl/ISA/X86`.

## Not checked

Nothing is half done: every module on the branch is in the build, with no `sorry`. The newest
`ConnectTip` modules were built as `ApplyFit`, `ApplyUnfit` and what they import. They have had no
lint, no `lake exe module-audit`, no axiom audit, and no row in `docs/block-validation.md`. The
whole library and `Tests` have not been built since the block validation branch was merged in.

## Next

1. Join the stages into one theorem for `ConnectTip` that gives the `connects` field of
   `X86/Chain/Step/StepCalls.lean`: `leads_applyOpen`, then the cached block or a new block and
   the read, then `leads_applyFetch` and `leads_applyCheck`, with `leads_applyFit` and
   `leads_applyUnfit` as its two continuations. `leads_applyUnfit` needs `t ≠ 0` for the reference
   record of the block, as `leads_applyFit` needs `b ≠ 0` for the block.
2. Run `lake build`, `lake lint` and `lake exe module-audit`. Register the theorem in
   `Tests/AxiomAudit.lean` and add its row to the docs.
3. btcd moved to 45552f56. Merge `wip/project-thread-ef8yb3`, and take 0e3d5023d and 4f0dbba1a from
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
