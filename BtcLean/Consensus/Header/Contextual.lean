import BtcLean.Consensus.Header.Timestamp
import BtcLean.Consensus.Header.Version
/-!
  # The contextual header rule

  Bitcoin Core v28.0's `ContextualCheckBlockHeader`
  (`src/validation.cpp:4159-4211`) checks, in order: `bad-diffbits`, the
  header's `nBits` equals `GetNextWorkRequired(pindexPrev, &block, params)`
  (lines 4165-4168); the checkpoint check (4170-4180); `time-too-old`
  (4182-4183); the BIP94 timewarp check on testnet4 and regtest only
  (4185-4195); `time-too-new` (4197-4200); and `bad-version` (4202-4208).

  `HeaderContext.chainRule` collects the three checks that depend only on the
  header and its position: the required `nBits`, the timestamp against the
  median time past, and the version. The required `nBits` is a parameter,
  `requiredBits : HeaderContext → UInt32`, so this module does not depend on
  the difficulty computation; the header rule of
  `Consensus/HeaderChain/Rule.lean` supplies it from `getNextWorkRequired`
  (`Consensus/Pow/Retarget.lean`). `HeaderContext.contextualRule` adds the future-time rule
  over an explicit clock reading; it is the only part that depends on the
  node rather than the chain. Order does not matter: each rule's
  requirement is a conjunction, so the order of Core's early returns does
  not change which headers are accepted.

  Left out, because they are not consensus rules: the checkpoint check, which
  Core runs only when `checkpoints_enabled` is set and which rejects forks
  below the last checkpoint, and `assumevalid`, which skips script checks and
  never rejects a header. The BIP94 timewarp check is left out because
  mainnet does not enable it. Proof of work (`high-hash`, in
  `CheckBlockHeader`, lines 3909-3916) is not contextual and is not part of
  this rule.

  Checked claims:

  * `HeaderContext.chainRule_holds_iff`: the chain rule holds exactly when the
    header's `nBits` is the required value, its time is after the median time
    past, and the version rule holds.
  * `HeaderContext.contextualRule_holds_iff`: the contextual rule holds
    exactly when the chain rule holds and the future-time rule holds for the
    given clock reading.
  * `HeaderContext.contextualRule_holds_of_le`: a header accepted at one
    clock reading is accepted at every later reading.
-/

namespace BtcLean.Consensus

namespace HeaderContext

/-- The rule Core's `bad-diffbits` check enforces
(`src/validation.cpp:4165-4168`): the header's `nBits` equals the value
`requiredBits` computes for its context. -/
def bitsRule (requiredBits : HeaderContext → UInt32) : Rule HeaderContext :=
  Rule.ofDecidable fun ctx => ctx.header.bits = requiredBits ctx

/-- The checks of `ContextualCheckBlockHeader` that depend only on the header
and its position: the required `nBits`, the timestamp after the median time
past, and the version. -/
def chainRule (requiredBits : HeaderContext → UInt32) (params : HeaderVersionParams) :
    Rule HeaderContext :=
  Rule.all [bitsRule requiredBits, timeAfterMedianRule, params.versionRule]

/-- The consensus checks of `ContextualCheckBlockHeader` on a mainnet-like
network, over a header context and the node's clock reading in whole
seconds: the chain rule and the future-time rule. -/
def contextualRule (requiredBits : HeaderContext → UInt32) (params : HeaderVersionParams) :
    Rule (HeaderContext × Nat) :=
  Rule.contramap Prod.fst (chainRule requiredBits params) ⊓
    Rule.contramap (fun input => (input.2, input.1.header)) futureTimeRule

/-- The chain rule holds exactly when the header's `nBits` is the required
value, its time is greater than the median time past of `previous`, and the
version rule holds. -/
theorem chainRule_holds_iff (requiredBits : HeaderContext → UInt32)
    (params : HeaderVersionParams) (ctx : HeaderContext) :
    (chainRule requiredBits params).Holds ctx ↔
      ctx.header.bits = requiredBits ctx ∧
        medianTimePast ctx.previous < ctx.header.time.toNat ∧
        params.versionRule.Holds ctx := by
  simp [chainRule, Rule.all, bitsRule, timeAfterMedianRule, Rule.ofDecidable, TimeAfterMedian]

/-- The contextual rule holds at clock reading `now` exactly when the chain
rule holds and the header's time is at most `now` plus two hours. -/
theorem contextualRule_holds_iff (requiredBits : HeaderContext → UInt32)
    (params : HeaderVersionParams) (ctx : HeaderContext) (now : Nat) :
    (contextualRule requiredBits params).Holds (ctx, now) ↔
      (chainRule requiredBits params).Holds ctx ∧
        ctx.header.time.toNat ≤ now + maxFutureBlockTime :=
  Iff.rfl

/-- A header context the contextual rule accepts at clock reading `now` is
accepted at every later reading `now'`. -/
theorem contextualRule_holds_of_le (requiredBits : HeaderContext → UInt32)
    (params : HeaderVersionParams) {ctx : HeaderContext} {now now' : Nat} (hle : now ≤ now')
    (h : (contextualRule requiredBits params).Holds (ctx, now)) :
    (contextualRule requiredBits params).Holds (ctx, now') :=
  ⟨h.1, futureTimeRule_holds_of_le (header := ctx.header) hle h.2⟩

end HeaderContext

end BtcLean.Consensus
