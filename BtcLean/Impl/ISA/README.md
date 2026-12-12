# Linked instructions

The block rule reads the symbol at the PC in the goal. We give it a mapping
and, where needed, an offset at which two paths join. It computes a candidate
block. Lean checks the complete decode before using the candidate in a proof.

## RV64

Checked claims:

* [Fetch](RV64/Fetch.lean) proves in `step_of_decodeAt` that a decode within a
  mapped symbol gives a step fetching from the same memory as data loads.
* [Block](RV64/Block.lean) proves in `finishes_block` that discharging the
  continuation gives a finite execution ending in a retired four-byte RET.
  A store ends the block. The next block needs a mapping of the updated memory.
* [FinalityDecode](RV64/FinalityDecode.lean) proves in `same_finality_bytes`
  that the two btcd finality symbols have identical bytes at different
  addresses. `btcd_decode_counts` and `core_decode_counts` check the complete
  162-byte and 114-byte symbols respectively.
* [Finality](RV64/Finality.lean) proves in `returns_isLockTimeSatisfied` that
  any mapped copy of the btcd symbol returns the lock-time verdict for the
  represented transaction and context. `both_layouts` instantiates the same
  contract at the release and fork addresses. Each call spills one word and
  preserves all registers outside the original write set.

Why it matters: A block can contain transactions that are too early to spend.
The proof connects the finality decision to the actual btcd loop over inputs.
It uses the local successful-access model. The separate
[Sail comparison](../../../Verification/ISA/SailCheck.lean) checks the decoded
operations and widths. Execution effects, memory permissions and full Script
verification remain open. See the [replay instructions](../../../Verification/ISA/README.md).
