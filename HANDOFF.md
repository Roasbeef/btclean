# Handoff: hash precomputation on x86-64

Written 2026-12-28. Branch `wip/project-thread-l02pll`.

The goal: Core's `PrecomputedTransactionData::Init<CTransaction>` on x86-64
leaves the hashes that the x86-64 spend theorems require. The statement is
`PreparesData` in
`BtcLean/Impl/ISA/X86/Chain/Scripts/PreparesData.lean`, with the call described
by `InitSite` in the same directory. The RV64 theorem of the same name is done.

## Proved

`preparesData` in `X86/Chain/Scripts/Init/Function.lean` proves `PreparesData`.
`#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` and `bv_decide`
certificates. There is no `sorry`.

## Open

1. `lake exe runLinter` passes on each new x86-64 module. `lake lint` and
   `lake exe module-audit` have not run on the merged tree.
2. `lake lint` failed on this branch before the merge (12 errors and many
   `#check` entries). Most are `docBlame` in the CoreSecp modules and names in
   the hash block files. One may belong to this work: an unused argument in
   `X86/HashServices.lean:24`. It is not fixed, since checking a fix needs a
   large rebuild.
3. The merged tree has not been built as a whole (see below).

## Assumed by the statement

The code of `Init` and of the hasher is linked. The library serves SHA-256.
The call passes `force` false, a fresh data object, one spent output for each
input, and ranges that do not overlap (`InitSite`).

`InitSite` first had the wrong stack alignment. It now says
`Owned 16 (r 4 - 65544#64, 65544)`. The x86-64 `ConnectBlock` work takes
`PreparesData` as a premise and was told.

## The merge in this branch

This branch now contains `wip/project-thread-xp9lxd` at `0cbf0f6a4`, where the
x86-64 block files live. The merge conflicted. For the eight Lean files with
conflicting hunks, `README.md` and `docs/next.md`, the hunks of this branch
were kept. Lists (imports, `blocks.tsv`, `AxiomAudit`, the ISA README) keep
both sides. **The merged tree has not been built as a whole.**
