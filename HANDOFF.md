# Handoff: btclean on the rebased btcd

Branch `wip/project-thread-ef8yb3`. This file covers only the move to the new btcd pin.
`docs/next.md` is the project handoff.

## Done

- The pin is btcd `45552f56` (branch `script-verify-goose-rebased` of Roasbeef/btcd) built with Go 1.26.12.
- The code images, data rows, address literals and Goose snapshot headers are regenerated or translated.
  No translated Go declaration changed. The six Goose generators matched at the new pin.
- No theorem was removed, weakened or skipped. Modules that fail are still in the build.

## Half done

The full build at the new pin was stopped on request on 2026-12-28 at 02:41 UTC, after 10,645
of 19,073 jobs. 23 modules had failed by then. Modules that import a failing module were not
built, so more failures will appear.

Three of the 23 are fixed in `d140ebc22` and built on their own: `RV64/TagHashCode`,
`RV64/TapscriptEntry` and `RV64/MethodTuckBlocks`. The other 20 are open:

| Module under `BtcLean/Impl/ISA/` | Why it fails | Owner thread, as far as known |
|---|---|---|
| `RV64/Chain/ContextParts` | `CheckBlockHeaderContext` changed | Prove btcd headers and chain selection |
| `RV64/Chain/AcceptParts` | `maybeAcceptBlockHeader` changed | Prove btcd headers and chain selection |
| `RV64/Chain/ProcessExit` | `ProcessBlock` changed | Prove btcd headers and chain selection |
| `RV64/Chain/ProcessParts` | `ProcessBlock` changed | Prove btcd headers and chain selection |
| `RV64/Chain/BtcdTestNetDifficulty` | `findPrevTestNetDifficulty` changed (field offsets) | Prove btcd headers and chain selection |
| `RV64/Chain/BtcdNextTarget` | `calcNextRequiredDifficulty` changed (field offsets) | Prove btcd headers and chain selection |
| `RV64/Chain/BtcdOrphansNone` | `processOrphans` changed | Prove btcd headers and chain selection |
| `X86/Chain/BtcdContextErrors` | `CheckBlockHeaderContext` changed | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdNextTarget` | `calcNextRequiredDifficulty` changed (field offsets) | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdAcceptErrors` | `maybeAcceptBlockHeader` changed | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdAcceptGrow` | `maybeAcceptBlockHeader` changed | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdAcceptLogs` | `maybeAcceptBlockHeader` changed | Extend block proof tools to x86-64 |
| `X86/Chain/BtcdAcceptTip` | not checked | Extend block proof tools to x86-64 |
| `RV64/Chain/BtcdConnectLogs` | `connectBestChain` changed (addresses fixed, stretches not) | Prove btcd's block connection and coins |
| `RV64/Chain/BtcdVerifyNone` | `verifyReorganizationValidity` changed | Prove btcd's block connection and coins |
| `RV64/Chain/BtcdJoinFlags` | `CheckConnectBlockTemplate` changed | Prove btcd's block connection and coins |
| `RV64/Chain/BtcdRepeatNeeded` | `bip0030CheckNeeded` changed (field offsets) | Prove btcd's block connection and coins |
| `RV64/Chain/BtcdChecker` | field offsets of `chaincfg.Params` | Prove btcd's block structure checks |
| `RV64/LeafHash` | address sum changed shape (translation, not a code change) | this branch |
| `RV64/EngineWitnessDigestLayout` | not checked; probably a stale address | this branch |

The owners come from who wrote each module and what the threads said. Confirm them before
relying on them. "Changed" means the function's machine code differs between the two builds.
`RV64/LeafHash` had one sum fixed in `267af7eb7` and fails on the next one. `scripts/repin/autofix.py`
with the new build log handles that kind.

## Next

1. Run `lake build` again and add each new failure to the table.
2. Tell a translation miss from a changed function: compare the function in the two binaries
   (`scripts/repin/README.md`). Fix misses in the scripts; re-prove changed functions.
3. Merge this branch into the merged round (`wip/project-thread-8lwdzw`, at `2be114470` when this stopped),
   and translate whatever that round added at the old pin.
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
