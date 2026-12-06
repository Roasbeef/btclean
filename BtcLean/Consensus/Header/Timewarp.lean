import BtcLean.Consensus.Header.Contextual
import BtcLean.Consensus.Pow.Params
/-!
  # The BIP94 timewarp check

  Bitcoin Core v28.0's `ContextualCheckBlockHeader` has one check that only
  networks with `enforce_BIP94` make, testnet4 and regtest
  (`src/validation.cpp:4186-4195`): a header at a period boundary, whose
  height `pindexPrev->nHeight + 1` is a multiple of the difficulty
  adjustment interval, is rejected with `time-timewarp-attack` when
  `block.GetBlockTime() < pindexPrev->GetBlockTime() - MAX_TIMEWARP`, with
  `MAX_TIMEWARP` 600 seconds (`src/consensus/consensus.h:35`). Core makes the
  comparison in `int64_t`, where both times are unsigned 32-bit values, so
  no overflow occurs, and `time < parentTime - 600` fails exactly when
  `parentTime ≤ time + 600` in the natural numbers, which is how
  `HeaderContext.timewarpRule` states it. The parent is the head of the
  context's previous list; a context without a parent (the genesis
  position, which Core never validates) passes.

  The rule is part of the header rule `HeaderChainParams.headerRule`
  (`HeaderChain/Rule.lean`). It accepts every context when `enforceBip94`
  is clear, as on mainnet, testnet3 and signet
  (`timewarpRule_holds_of_not_bip94`), so on those networks the header rule
  is the rule without it.

  Checked claims:
  * `HeaderContext.timewarpRule_holds_of_not_bip94`: without
    `enforce_BIP94` the timewarp rule accepts every context.
  * `HeaderContext.timewarpRule_holds_iff`: with it, the rule holds exactly
    when the header is off a period boundary, has no parent, or has a time
    no more than 600 seconds before its parent's.
-/

namespace BtcLean.Consensus

/-- The furthest a period's first header may be timestamped before its
parent under BIP94, in seconds (`MAX_TIMEWARP`, `consensus/consensus.h:35`). -/
def maxTimewarp : Nat := 600

namespace HeaderContext

/-- The BIP94 timewarp check (`time-timewarp-attack`,
`validation.cpp:4186-4195`): under `enforce_BIP94`, a header at a period
boundary is timestamped no more than `maxTimewarp` seconds before its
parent. -/
def timewarpRule (p : PowParams) : Rule HeaderContext :=
  Rule.ofDecidable fun ctx =>
    p.enforceBip94 = true → ctx.height % p.interval = 0 →
      ∀ parent ∈ ctx.previous.head?, parent.time.toNat ≤ ctx.header.time.toNat + maxTimewarp

/-- Without `enforce_BIP94` the timewarp rule accepts every context. -/
theorem timewarpRule_holds_of_not_bip94 {p : PowParams} (h : p.enforceBip94 = false)
    (ctx : HeaderContext) : (timewarpRule p).Holds ctx := by
  simp [timewarpRule, Rule.ofDecidable, h]

/-- With `enforce_BIP94`, the timewarp rule holds exactly when the header's
height is not a multiple of the interval, or the context has no parent, or
the parent's time is at most the header's time plus 600 seconds. -/
theorem timewarpRule_holds_iff {p : PowParams} (h : p.enforceBip94 = true)
    (ctx : HeaderContext) :
    (timewarpRule p).Holds ctx ↔
      (ctx.height % p.interval = 0 →
        ∀ parent ∈ ctx.previous.head?, parent.time.toNat ≤ ctx.header.time.toNat + 600) := by
  simp [timewarpRule, Rule.ofDecidable, h, maxTimewarp]

end HeaderContext

end BtcLean.Consensus
