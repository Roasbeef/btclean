# BtcLean/Impl

Models of code that exists in the world, checked against the abstract
consensus specs it must realize: level-order vector layouts and
transcriptions of Bitcoin Core's own consensus code, and a Goose translation
of btcd's absolute finality helper. The binary proofs check linked
RV64 and x86-64 instructions in both btcd and Core. Everything here
is evidence about an implementation, not infrastructure of our own — the
packed executable forms of the spec codecs live beside their types, with
the class and combinators described in the [`Packed` overview](../Packed/README.md).
These are runtime implementations for this repository, not models of anyone
else's code. `Consensus/` is the reasoning substrate, chosen for clear facts
about protocol behavior and heavily informed by Core without being
definitionally identical to it. `Impl/BitcoinCore` models the code-shaped side;
the intended bridge is a refinement/equivalence theorem over observable
behavior — accepted raw block histories and resulting state transitions. That
separation also lets forks and independent implementations be compared against
the same consensus object instead of making Core's internal structure the
definition of Bitcoin.

## `BtcLean.Impl.BitcoinCore`

Bitcoin's bottom-up merkle computation over a flat vector, and Bitcoin Core's
`ComputeMerkleRoot` (`src/consensus/merkle.cpp`) — the fused variant that also
computes the `mutated` flag — transcribed and checked against the tree spec.
This lives under `Impl/` because level-folding is a fact about the vector layout,
not the tree: `computeRoot`, the plain bottom-up fold, is proved equal to the
spec's `root` by `computeRoot_eq_root`, and Core's `computeMerkleRoot` adds the
duplicate scan on top. The transcription is up to the imperative-to-functional
rendering, not a literal copy: Core's `while` loop becomes a recursion, its sticky
`bool mutation` the OR of each level's scan folded up through the returns.
The fidelity point is the *ordering*: Core scans each level for an adjacent
duplicate **before** it pads, so a duplicate that padding synthesizes is never
compared to its twin (the CVE-2012-2459 defense). The model is computable and run
on concrete vectors at build time: the attack list `[1, 2, 3, 3]` sets `mutated`,
the distinct `[1, 2, 3]` does not, `[1, 2, 2]` (the scan-before-pad discriminator)
does not, and `[7, 7]` is canonical yet mutates — Core is strictly stronger.

Checked claims:

- `computeRoot_eq_root`: the bottom-up vector fold computes the spec's tree root.
- `canonical_of_not_mutated`: a leaf list Core accepts (`mutated = false`) is the
  spec's `Canonical` — unconditionally, no distinctness, no collision caveat. The
  converse fails (`[a, a]` is canonical yet mutates), so Core's scan is strictly
  stronger and no transaction-distinctness hypothesis is needed or used.
- `eq_of_computeMerkleRoot_eq_of_not_mutated`: two nonempty equal-width lists Core
  accepts with equal roots are equal — or inputs at a common tree path collide
  under double-SHA-256. Core's single check recovers the binding
  `root_binding_of_canonical` provides.
- `computeMerkleRoot_fst`: the root Core returns is exactly `computeRoot` (hence
  the spec `root`) on every input — anchored to real chain data through the
  `Block.merkleCommits` checks, and confirmed on block 481824 under `lake test`
  (its `mutated` flag is clear, agreeing with Core, which accepted the block).

Why it matters: this closes the gap between the algorithm Bitcoin Core actually
runs and the repo's separated root/canonicality model. Core fuses the root and a
duplicate scan into one pass; the spec factors them apart, and passing Core's
scan is proved to imply the canonicality that recovers the binding — the one-way
direction that matters, since Core is strictly stronger than canonicality
requires.

## `BtcLean.Impl.Btcd`

The word-level result of btcd’s Go helper agrees with the existing Boolean
absolute lock-time rule on every represented transaction and context. The
Perennial proof follows the translated function through the Unix method and
the input loop. [Checked claims](Btcd/README.md) · [Replay the Go proof](../../Verification/Btcd/README.md)

The Linux/riscv64 proof fetches the linked bytes and follows execution through
the return instruction, including the Go argument spill and both Unix clock
representations. [Executable proof and replay](../../Verification/Btcd/RiscV/README.md)

The same executable records the next byte offset and Tapscript opcode ordinal
for an executed `OP_CODESEPARATOR`, as specified by the Lean execution rule.
[Script handler proof and replay](../../Verification/Btcd/ScriptVM/README.md)

## `BtcLean.Impl.ISA`

The [block proofs](ISA/README.md) check finality in btcd and Core on both
architectures. Core walks a contiguous input vector. Each proof checks
the guard comparison and return without an external call. With the
stated memory permissions, all four finality proofs also check the
instruction fetches, data reads and stack writes.
They also check finality and both one-byte tokenizer returns in the original
RV64 release. Both fork builds have proofs for stopped tokenizers,
one-byte tokens and all complete data pushes with either write barrier setting.
Under the [two Go helper contracts](../../Verification/ISA/README.md#go-error-contracts)
malformed pushes return false with a
non-nil error and preserve the cursor, opcode pointer and payload slice
header. Backing bytes stay intact when protected outside the caller's writes.
With the barrier enabled, the runtime provides private buffer space and a
[flush contract](../../Verification/ISA/README.md#write-barrier-reservations)
when a reservation exceeds the remaining space.
On both fork builds the [linked OP_SUCCESS scanner](ISA/README.md#scripthasopsuccess-on-both-fork-builds)
initializes its own tokenizer and agrees with the Lean scan under those
conditions, given sufficient stack and the stated memory layout. Each
iteration uses the proof of Next on the unread suffix.
The [four pinned binaries](../../Verification/ISA/README.md)
give us separate targets for the Script and cross-client proofs.
