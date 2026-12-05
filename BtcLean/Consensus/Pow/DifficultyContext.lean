import BtcLean.Consensus.Rule
import BtcLean.Consensus.Pow.Retarget
/-!
  # The required-bits rule

  Bitcoin Core v28.0's `ContextualCheckBlockHeader` rejects a header whose
  `nBits` differs from `GetNextWorkRequired` of its parent with
  `bad-diffbits` (`src/validation.cpp:4167-4168`). `DifficultyContext` is
  the input that rule reads: the candidate header, the previous headers
  tip-first, and the height of the newest previous header.
  `PowParams.requiredBitsRule` is the rule.

  The context does not authenticate its contents: the height is supplied,
  and the previous headers are not checked to link to each other or to the
  candidate. A header-chain rule that composes this one supplies those
  facts. The rule fails when the list is too short for
  `getNextWorkRequired` to decide, so a context must carry at least the
  previous header, `interval` headers at a period boundary, and, with
  minimum difficulty blocks, the headers back to the last boundary or the
  last header not at the limit.

  Checked claims:

  * `PowParams.requiredBitsRule`: the checked rule over a context.
  * `PowParams.requiredBitsRule_holds_of_not_boundary`: without minimum
    difficulty blocks, off a boundary the rule holds exactly when the
    candidate keeps the previous header's bits.
  * `PowParams.requiredBitsRule_holds_of_boundary`: at a boundary the rule
    holds exactly when the header `interval - 1` back exists and the
    candidate's bits are `calculateNextWorkRequired` of the previous header
    and that one.
-/

namespace BtcLean.Consensus

/-- The input of the required-bits rule: a candidate header and the headers
before it. -/
structure DifficultyContext where
  /-- The height of the newest previous header (Core's `pindexPrev->nHeight`). -/
  prevHeight : Nat
  /-- The previous headers, newest first; the head is at `prevHeight`. -/
  prevHeaders : List BlockHeader
  /-- The candidate header. -/
  header : BlockHeader

namespace PowParams

/-- The required-bits rule (`bad-diffbits`): the candidate's bits are the bits
`getNextWorkRequired` computes from the previous headers and the candidate's
time. -/
def requiredBitsRule (p : PowParams) : Rule DifficultyContext :=
  Rule.ofDecidable fun c =>
    p.getNextWorkRequired c.prevHeight c.prevHeaders c.header.time = some c.header.bits

/-- Without minimum difficulty blocks, off a period boundary the rule holds
exactly when the candidate's bits are the previous header's. -/
theorem requiredBitsRule_holds_of_not_boundary (p : PowParams)
    (hmin : p.allowMinDifficultyBlocks = false) {prevHeight : Nat}
    (h : (prevHeight + 1) % p.interval ≠ 0) (last : BlockHeader) (rest : List BlockHeader)
    (header : BlockHeader) :
    p.requiredBitsRule.Holds ⟨prevHeight, last :: rest, header⟩ ↔ header.bits = last.bits := by
  simp only [requiredBitsRule, Rule.ofDecidable, getNextWorkRequired_of_not_boundary p hmin h,
    Option.some.injEq]
  exact eq_comm

/-- At a period boundary the rule holds exactly when the header `interval - 1`
back exists and the candidate's bits are `calculateNextWorkRequired` of the
previous header and that one. -/
theorem requiredBitsRule_holds_of_boundary (p : PowParams) {prevHeight : Nat}
    (h : (prevHeight + 1) % p.interval = 0) (last : BlockHeader) (rest : List BlockHeader)
    (header : BlockHeader) :
    p.requiredBitsRule.Holds ⟨prevHeight, last :: rest, header⟩ ↔
      ∃ first, (last :: rest)[p.interval - 1]? = some first ∧
        header.bits = p.calculateNextWorkRequired last first := by
  simp only [requiredBitsRule, Rule.ofDecidable, getNextWorkRequired_of_boundary p h,
    Option.map_eq_some_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

end PowParams

end BtcLean.Consensus
