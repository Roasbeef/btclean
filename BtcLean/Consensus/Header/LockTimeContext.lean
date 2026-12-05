import BtcLean.Consensus.Header.Timestamp
import BtcLean.Consensus.Activation.Finality
/-!
  # The lock-time context of a header

  Bitcoin Core v28.0's `ContextualCheckBlock` checks every transaction of a
  block with `IsFinalTx(tx, nHeight, nLockTimeCutoff)`, where `nHeight` is
  `pindexPrev->nHeight + 1` and, once the CSV deployment is active,
  `nLockTimeCutoff` is `pindexPrev->GetMedianTimePast()`; before that it is
  the block's own time (`src/validation.cpp:4220-4240`). This is BIP113.
  `TxContext` names both clocks, and `TxBody.finalityRules` takes the
  activation height as a parameter (on mainnet, the CSV height 419,328,
  `ScriptFlagParams.mainnet.checkSequenceVerifyHeight`).

  `HeaderContext.txContext` fills a `TxContext` from a header context: the
  height, the header's time, and `medianTimePast ctx.previous`, the median
  time past of the parent. That last value is exactly Core's
  `pindexPrev->GetMedianTimePast()`, so the median time past of this
  directory is the value the finality rules must be given.

  `TxBody.finalityRules_holds_of_le` needs the hypothesis that the median
  time past is at most the block time. For a context built this way that
  hypothesis follows from the `time-too-old` rule, which is the link
  `HeaderContext.finalityRules_holds_txContext_iff` states.

  Checked claims:

  * `HeaderContext.txContext_clockOrder`: when a header passes the
    `time-too-old` rule, its context's median time past is at most its block
    time.
  * `HeaderContext.finalityRules_holds_txContext_iff`: at or after the
    activation height, for a header that passes the `time-too-old` rule, the
    finality bundle holds exactly when median-time-past finality holds.
  * `LockTime.past_medianTimePast_of_timestampsAfterMedian`: along a header
    list that satisfies the timestamp rule, a lock time that has passed at
    an earlier tip's height and median time past has also passed at any
    later tip with a height at least as large.
-/

namespace BtcLean.Consensus

namespace HeaderContext

/-- The transaction context of the block whose header is validated in `ctx`:
its height, its header time, and the median time past of its parent. -/
def txContext (ctx : HeaderContext) : TxContext where
  height := ctx.height
  blockTime := ctx.header.time.toNat
  medianTimePast := medianTimePast ctx.previous

/-- If a header's time is after the median time past of its parent, the
transaction context built from it has median time past at most its block
time. -/
theorem txContext_clockOrder {ctx : HeaderContext} (h : timeAfterMedianRule.Holds ctx) :
    ctx.txContext.medianTimePast ≤ ctx.txContext.blockTime :=
  Nat.le_of_lt h

/-- At or after the activation height, for a header whose time is after the
median time past of its parent, the finality bundle holds for a transaction
in the header's context exactly when median-time-past finality holds. -/
theorem finalityRules_holds_txContext_iff (firstHeight : Nat) (body : TxBody)
    {ctx : HeaderContext} (active : firstHeight ≤ ctx.height)
    (h : timeAfterMedianRule.Holds ctx) :
    (TxBody.finalityRules firstHeight).Holds (ctx.txContext, body) ↔
      body.LockTimeSatisfied .medianTimePast ctx.txContext :=
  TxBody.finalityRules_holds_of_le firstHeight body ctx.txContext active
    (txContext_clockOrder h)

end HeaderContext

/-- If a tip-first header list `newer ++ older` satisfies the timestamp rule
throughout, a lock time that has passed at height `height` and the median
time past of `older` has also passed at any height `height' ≥ height` and
the median time past of `newer ++ older`. -/
theorem LockTime.past_medianTimePast_of_timestampsAfterMedian (lockTime : LockTime)
    {newer older : List BlockHeader} (hchain : TimestampsAfterMedian (newer ++ older))
    {height height' : Nat} (hheight : height ≤ height')
    (h : lockTime.Past height (medianTimePast older)) :
    lockTime.Past height' (medianTimePast (newer ++ older)) := by
  have hmono := medianTimePast_le_of_timestampsAfterMedian newer older hchain
  cases lockTime with
  | disabled => trivial
  | blockHeight lockHeight => exact Nat.lt_of_lt_of_le h hheight
  | blockTime lockTime => exact Nat.lt_of_lt_of_le h hmono

end BtcLean.Consensus
