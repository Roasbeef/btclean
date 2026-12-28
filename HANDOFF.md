# Handoff: hash precomputation on x86-64

Written 2026-12-28. Branch `wip/project-thread-l02pll`.

The goal: Core's `PrecomputedTransactionData::Init<CTransaction>` on x86-64
leaves the hashes that the x86-64 spend theorems require. The statement is
`PreparesData` in
`BtcLean/Impl/ISA/X86/Chain/Scripts/PreparesData.lean`, with the call described
by `InitSite` in the same directory. The RV64 theorem of the same name is done.

## Proved (all under `X86/Chain/Scripts/Init/`, no `sorry`)

| File | Claim |
| --- | --- |
| `HashOfHash`, `Words`, `Inputs`, `Outputs`, `SpentAmounts`, `SpentScripts` | the six helper functions and the hasher calls |
| `Frame` | what `Init` keeps across its calls |
| `Scan` | the loop over the inputs, `+361` to `+406` or `+539` |
| `Entry` | entry to the loop head (`leads_entry`) and the return (`leads_exit`) |
| `Compute` | `leads_singles` (`+406` to `+515`), `leads_doubles` (`+839` to `+523`) |

## Half done

`Init/Spent.lean.wip` is a draft of `leads_spent` (`+632` to `+539`). It is not
a module. Its head lists what is missing.

## Next

1. Finish `leads_spent` and move it into `Compute.lean`.
2. Write `Init/Function.lean` with `theorem preparesData`. Model it on
   `RV64/Chain/Scripts/Init/Function.lean`. It runs `leads_entry`,
   `leads_inputScan`, then either `leads_exit` or `leads_singles`, the branch at
   `+515` (`leads_doubles`), the branch at `+523` (`leads_spent`) and
   `leads_exit`.
3. Run `lake lint`, `#print axioms` and `lake exe module-audit`. None has run on
   the x86-64 files.
4. `lake lint` failed on this branch before this work (12 errors and many
   `#check` entries, among them `docBlame` in the CoreSecp modules and an unused
   argument in `X86/HashServices.lean:24`).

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
