import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Header.LockTimeContext
/-!
  # Block finality (`bad-txns-nonfinal`, absolute lock times)

  Bitcoin Core v28.0's `ContextualCheckBlock` (`src/validation.cpp:4220-4240`)
  rejects a block with `bad-txns-nonfinal` unless every transaction of the
  block, the coinbase included, passes `IsFinalTx(tx, nHeight,
  nLockTimeCutoff)` (`src/consensus/tx_verify.cpp:17-37`). `nHeight` is
  `pindexPrev->nHeight + 1`, the height of the new block. `nLockTimeCutoff`
  is `pindexPrev->GetMedianTimePast()` when the CSV deployment is active
  after `pindexPrev`, and the block's own time otherwise. CSV is buried, so
  `DeploymentActiveAfter(pindexPrev, …, DEPLOYMENT_CSV)` is `nHeight >=
  CSVHeight` (`src/deploymentstatus.h:13-18`), 419,328 on mainnet
  (`ScriptFlagParams.mainnet.checkSequenceVerifyHeight`).

  `IsFinalTx` is the tree's lock-time checker `TxBody.isLockTimeSatisfied`
  and its specification `TxBody.LockTimeSatisfied`
  (`Consensus/TxContextual.lean`), whose raw-field form
  `TxBody.lockTimeSatisfied_iff_core` is Core's: the lock time is zero, or
  it is below the height (when it is below `lockTimeThreshold`) or below
  the cutoff (otherwise), or every input has sequence `0xffffffff`. The
  separate raw transcription `TxBody.isFinal` was retired as a duplicate.
  Core compares in `int64_t`; the lock time is a
  `uint32_t`, the height is a nonnegative `int`, and the cutoff is a median
  time past or block time, both read from `uint32_t` fields, so every value
  is nonnegative and below `2 ^ 63`, and comparing them as natural numbers
  gives the same result. `blockFinalityRule` is the loop of
  `ContextualCheckBlock` over a height, the previous headers tip-first (the
  parent first, as in `HeaderContext`), and the block: every transaction
  passes the checker under the clock `lockTimeClock` selects, in the
  transaction context of the block's header context, whose selected time
  is Core's `nLockTimeCutoff` (`lockTimeCutoff_eq_timeFor`).

  The tree also states finality per transaction. `Tx.Admissible` carried
  it for non-coinbase transactions only, under a clock the caller chose,
  until that field was retired as a duplicate of this rule.
  `TxBody.finalityRules` always
  requires block-time finality as well as median-time-past finality from
  the activation height on. Core uses the median time past alone from the
  CSV height on. The two agree when the block's time is after the median
  time past of its parent, which is Core's `time-too-old` header rule; this
  module states both directions: the bundle always implies the block rule,
  and under the header rule they are equivalent at every height.

  The coinbase is checked like every other transaction. Its single input's
  sequence is `0xffffffff` by convention, not by any consensus rule, so a
  coinbase with another sequence is final only when its lock time is zero or
  has passed. The theorems on transactions with exactly one input state
  this case.

  Checked claims:

  * `lockTimeCutoff_eq_timeFor`: the cutoff Core chooses is the time
    `lockTimeClock` selects from the header context's `txContext`.
  * `blockFinalityRule_holds_iff`: the block rule holds exactly when every
    transaction satisfies `LockTimeSatisfied` with the clock `lockTimeClock`
    selects at the block's height.
  * `blockFinalityRule_holds_of_finalityRules`: if every transaction passes
    the finality bundle `TxBody.finalityRules` at the CSV height, the block
    rule holds.
  * `blockFinalityRule_holds_iff_finalityRules`: for a block whose time is
    after the median time past of its parent, the block rule holds exactly
    when every transaction passes the finality bundle.
  * `TxBody.lockTimeSatisfied_of_single_input_iff`: a transaction with one
    input is final exactly when its lock time is zero, its lock time has
    passed, or that input's sequence is `0xffffffff`.
  * `blockFinalityRule_not_holds_of_single_input`: a block containing a
    one-input transaction, such as a coinbase, whose input sequence is not
    `0xffffffff` and whose nonzero height lock time is at least the block's
    height, fails the rule.
-/

namespace BtcLean

/-- A transaction with the single input `input` satisfies its absolute
lock-time condition under a clock and context exactly when its lock time is
zero, or its lock time is below the context's height or the selected time
that Core compares it with, or `input` has sequence `sequenceFinal`. -/
theorem TxBody.lockTimeSatisfied_of_single_input_iff {body : TxBody} {input : TxIn}
    (hinputs : body.inputs.val = [input]) (clock : LockTimeClock) (ctx : TxContext) :
    body.LockTimeSatisfied clock ctx ↔
      body.lockTime = 0
        ∨ body.lockTime.toNat <
          (if body.lockTime.toNat < Consensus.lockTimeThreshold then ctx.height
            else ctx.timeFor clock)
        ∨ input.sequence = Consensus.sequenceFinal := by
  rw [TxBody.lockTimeSatisfied_iff_core]
  simp [hinputs]

namespace Consensus

/-- The clock BIP113 selects for absolute lock times in a block at `height`:
the median time past of the parent from the CSV height on, the block's own
time before it (`src/validation.cpp:4224-4233`). -/
def lockTimeClock (p : ChainParams) (height : Nat) : LockTimeClock :=
  if p.scriptFlags.checkSequenceVerifyHeight ≤ height then .medianTimePast else .blockTime

/-- Core's `nLockTimeCutoff` for a block at `height` with header `header` and
previous headers `previous` (tip-first): `medianTimePast previous` from the
CSV height on, and the header's time before it
(`src/validation.cpp:4224-4233`). -/
def lockTimeCutoff (p : ChainParams) (height : Nat) (previous : List BlockHeader)
    (header : BlockHeader) : Nat :=
  if p.scriptFlags.checkSequenceVerifyHeight ≤ height then medianTimePast previous
  else header.time.toNat

/-- Core's cutoff is the time `lockTimeClock` selects from the transaction
context of the header context at that height and position. -/
theorem lockTimeCutoff_eq_timeFor (p : ChainParams) (height : Nat)
    (previous : List BlockHeader) (header : BlockHeader) :
    lockTimeCutoff p height previous header =
      (HeaderContext.mk height previous header).txContext.timeFor (lockTimeClock p height) := by
  unfold lockTimeCutoff lockTimeClock
  split <;> rfl

/-- Core's absolute-lock-time check of a block (`bad-txns-nonfinal`,
`src/validation.cpp:4235-4240`) over its height, its previous headers
tip-first and the block: every transaction, the coinbase included, passes
`IsFinalTx`, the checker `TxBody.isLockTimeSatisfied`, under the clock
`lockTimeClock` selects at the height, in the transaction context of the
block's header context, whose selected time is Core's cutoff. -/
def blockFinalityRule (p : ChainParams) : Rule (Nat × List BlockHeader × Block) :=
  Rule.ofDecidable fun input =>
    ∀ tx ∈ input.2.2.txs.val,
      tx.body.isLockTimeSatisfied (lockTimeClock p input.1)
        (HeaderContext.mk input.1 input.2.1 input.2.2.header).txContext = true

/-- The block rule holds exactly when every transaction satisfies
`LockTimeSatisfied` under the clock `lockTimeClock` selects at the height,
in the transaction context of the block's header context. -/
theorem blockFinalityRule_holds_iff (p : ChainParams) (height : Nat)
    (previous : List BlockHeader) (b : Block) :
    (blockFinalityRule p).Holds (height, previous, b) ↔
      ∀ tx ∈ b.txs.val, tx.body.LockTimeSatisfied (lockTimeClock p height)
        (HeaderContext.mk height previous b.header).txContext := by
  change (∀ tx ∈ b.txs.val, _) ↔ _
  exact forall₂_congr fun tx _ => TxBody.isLockTimeSatisfied_iff

/-- If every transaction of the block passes the finality bundle
`TxBody.finalityRules` with the CSV height as its activation height, in the
transaction context of the block's header context, the block rule holds. -/
theorem blockFinalityRule_holds_of_finalityRules (p : ChainParams) (height : Nat)
    (previous : List BlockHeader) (b : Block)
    (h : ∀ tx ∈ b.txs.val, (TxBody.finalityRules p.scriptFlags.checkSequenceVerifyHeight).Holds
      ((HeaderContext.mk height previous b.header).txContext, tx.body)) :
    (blockFinalityRule p).Holds (height, previous, b) := by
  rw [blockFinalityRule_holds_iff]
  intro tx htx
  have hbundle := h tx htx
  unfold lockTimeClock
  split
  · exact hbundle.2 ‹_›
  · exact hbundle.1

/-- For a block whose time is after the median time past of its parent
(Core's `time-too-old` rule), the block rule holds exactly when every
transaction passes the finality bundle `TxBody.finalityRules` with the CSV
height as its activation height. -/
theorem blockFinalityRule_holds_iff_finalityRules (p : ChainParams) (height : Nat)
    (previous : List BlockHeader) (b : Block)
    (htime : HeaderContext.timeAfterMedianRule.Holds (HeaderContext.mk height previous b.header)) :
    (blockFinalityRule p).Holds (height, previous, b) ↔
      ∀ tx ∈ b.txs.val, (TxBody.finalityRules p.scriptFlags.checkSequenceVerifyHeight).Holds
        ((HeaderContext.mk height previous b.header).txContext, tx.body) := by
  rw [blockFinalityRule_holds_iff]
  refine forall₂_congr fun tx _ => ?_
  unfold lockTimeClock
  split
  · exact (HeaderContext.finalityRules_holds_txContext_iff _ tx.body ‹_› htime).symm
  · rename_i hbefore
    exact (TxBody.finalityRules_holds_before _ tx.body _ (Nat.lt_of_not_le hbefore)).symm

/-- A block that contains a transaction with a single input whose sequence
is not `sequenceFinal`, and whose lock time is a nonzero height lock at
least the block's height, fails the block rule. A coinbase has a single
input, so this applies to it. -/
theorem blockFinalityRule_not_holds_of_single_input (p : ChainParams) {height : Nat}
    {previous : List BlockHeader} {b : Block} {tx : Tx} {input : TxIn}
    (htx : tx ∈ b.txs.val) (hinputs : tx.body.inputs.val = [input])
    (hsequence : input.sequence ≠ sequenceFinal) (hzero : tx.body.lockTime ≠ 0)
    (hheightLock : tx.body.lockTime.toNat < lockTimeThreshold)
    (hle : height ≤ tx.body.lockTime.toNat) :
    ¬ (blockFinalityRule p).Holds (height, previous, b) := by
  intro h
  have hfinal := (blockFinalityRule_holds_iff p height previous b).mp h tx htx
  rw [TxBody.lockTimeSatisfied_of_single_input_iff hinputs] at hfinal
  simp only [hheightLock, ↓reduceIte] at hfinal
  change _ ∨ _ < height ∨ _ at hfinal
  rcases hfinal with hlockZero | hlt | hfinalSequence
  · exact hzero hlockZero
  · omega
  · exact hsequence hfinalSequence

end Consensus

end BtcLean
