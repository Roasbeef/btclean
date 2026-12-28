# Handoff: btclean on the rebased btcd

Branch `wip/project-thread-ef8yb3`. This file covers only the move to the new btcd pin.
`docs/next.md` is the project handoff.

## Done

- The pin is btcd `45552f56` (branch `script-verify-goose-rebased` of Roasbeef/btcd) built with Go 1.26.12.
- The code images, data rows, address literals and Goose snapshot headers are regenerated or translated.
  No translated Go declaration changed. The six Goose generators matched at the new pin.
- No theorem was removed, weakened or skipped. Modules that fail are still in the build.

## Half done

The first full build at the new pin was still running when this was written. The list below
is what had failed when about 8,300 of 19,100 jobs were done. Modules that import a failing
module were not built, so more will appear.

| Module under `BtcLean/Impl/ISA/` | Function whose code changed | Owner thread, as far as known |
|---|---|---|
| `RV64/Chain/ContextParts` | `CheckBlockHeaderContext` | Prove btcd headers and chain selection |
| `RV64/Chain/AcceptParts` | `maybeAcceptBlockHeader` | Prove btcd headers and chain selection |
| `RV64/Chain/ProcessExit`, `ProcessParts` | `ProcessBlock` | Prove btcd headers and chain selection |
| `RV64/Chain/BtcdChecker` | field offsets of `chaincfg.Params` | Prove btcd's block structure checks (fixing it) |
| `RV64/Chain/BtcdConnectLogs` | `connectBestChain` (the addresses are fixed; the stretches are not) | Prove btcd's block connection and coins |
| `RV64/Chain/BtcdTestNetDifficulty` | difficulty adjustment | Prove btcd headers and chain selection |
| `X86/Chain/BtcdContextErrors` | `CheckBlockHeaderContext` | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdAcceptErrors`, `BtcdAcceptGrow` | `maybeAcceptBlockHeader` | Extend block proof tools to x86-64 |

The owners come from who wrote each module and what the threads said. Confirm them before relying on them.

## Next

1. Finish `lake build` and add each new failure to the table.
2. Tell a translation miss from a changed function: compare the function in the two binaries
   (`scripts/repin/README.md`). Fix misses in the scripts; re-prove changed functions.
3. Merge this branch into the merged round, and translate whatever that round added at the old pin.
4. Run the audits in `docs/next.md`. None has run at the new pin.

## Assumed or open

- The binaries do not embed the source commit (`-buildvcs=false`), so re-signing the btcd
  commits would change the pinned hash but no address. Whether to sign them is not decided.
- The x86-64 range of boxed limit messages `(0xb062c8, 1024)` was chosen by hand and covers
  the values the comparison paired (`0xb062e1` to `0xb066c0`).
- The RV64 table of limits grew from 1192 to 1200 bytes because the new toolchain put one more
  constant inside it.
- Address literals that no proof checks could be wrong without failing the build; only the
  extractor's image comparison and the proofs check them.
