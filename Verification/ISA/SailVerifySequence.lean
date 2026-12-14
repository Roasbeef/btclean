import SailVerifySequenceReturn
import BtcLean.Impl.ISA.Spend.SequenceFour

/-!
  # RV64 Core push sequences on the paired Sail path

  Use the checked Core run from the four-machine agreement with
  empty unlocking script and all flags clear. The locking interpreter
  sees the supplied sequence. Both return instructions retire in
  Sail. The concrete runtime supplies only the four external services
  described by `External`.

  Checked claims:
  * Initial memory maps every allowed symbol for any locking script
    within 10,000 bytes.
  * The paired client returns the independent scriptCheck verdict
    through depth 1,000 and rejects at depth 1,001 with status seven.
  * A block within the weight limit provides the input-count bound.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (memory regs live)
open VerifyWitness (sp low fill)
open Spend (PushSequence pushTruth)

variable {bytes : List UInt8} {tokens : List Script.Token} {verdict : Bool}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}

/-- Every executable symbol is certified at its actual address in
the caller's memory alongside the supplied locking bytes. -/
theorem initial (small : bytes.length ≤ 10000) : Loaded permissions Images (memory bytes) := by
  intro a code part
  refine ⟨VerifySequenceFixture.executable part ?_, ?_, fetches part⟩
  · cases part <;> decide +kernel
  have ok := VerifySequenceFixture.ordered small
  cases part
  · exact EngineWitness.Segment.mapped (i := 9) ok rfl
  · exact EngineWitness.Segment.mapped (i := 10) ok rfl
  · exact EngineWitness.Segment.mapped (i := 11) ok rfl
  · exact EngineWitness.Segment.mapped (i := 14) ok rfl
  · exact EngineWitness.Segment.mapped (i := 15) ok rfl
  · exact EngineWitness.Segment.mapped (i := 16) ok rfl
  · exact EngineWitness.Segment.mapped (i := 17) ok rfl
  · exact EngineWitness.Segment.mapped (i := 18) ok rfl
  · exact EngineWitness.Segment.mapped (i := 19) ok rfl
  · exact EngineWitness.Segment.mapped (i := 20) ok rfl
  · exact EngineWitness.Segment.mapped (i := 21) ok rfl

/-- The same two boundaries connect the verifier prefix, locking
interpreter return and verifier return. The checked interpreter
postcondition identifies every item and the precise success or
excess status. The final return includes the caller frame. -/
def PairedSpend (bytes : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  let start : State := ⟨coreRV64VerifyScriptBase, regs, memory bytes⟩
  ∃ s t, Memset.Via permissions fill respond [sp + 217, sp + 258, sp + 345, sp + 386] start s ∧
    PairedPath start s ∧ PairedRun s (· = t) ∧
    if tokens.length ≤ 1000 then
      (∃ array count items,
        Verify.SequencePushed permissions live respond 0 0x5300 sp array count items tokens s t) ∧
      PairedRun t (Verify.Returned regs live (memory bytes) sp low verdict
        (Verify.pushStatus (pushTruth tokens) verdict))
    else
      (∃ array items,
        Verify.ExcessPushed permissions live respond 0 0x5300 sp array items tokens s t) ∧
      PairedRun t (Verify.Returned regs live (memory bytes) sp low verdict 7)

/-- Both checked Core paths admit the corresponding paired
execution, with the same returned stack and verifier verdict. -/
theorem liftRun (small : bytes.length ≤ 10000)
    (run : Spend.SequenceFixture.CoreRV64 bytes tokens verdict) :
    PairedSpend bytes tokens verdict := by
  unfold Spend.SequenceFixture.CoreRV64 at run
  split at run
  · rename_i depth
    obtain ⟨s, t, _, array, count, items, start, pushed, trace, endRun⟩ := run
    obtain ⟨_, _, ⟨_, _, _, loop, _, free⟩, back, ret, step⟩ := pushed.1
    obtain ⟨prefixRun, body, images⟩ :=
      interpreter (initial small) start loop free back ret step
    exact ⟨s, t, start, prefixRun, body, by
      rw [ite_eq_left depth]
      exact ⟨⟨array, count, items, pushed⟩, cleanup images trace endRun⟩⟩
  rename_i depth
  obtain ⟨s, t, array, items, start, pushed, endRun⟩ := run
  obtain ⟨_, _, ⟨_, _, _, loop, _, free⟩, back, ret, step⟩ := pushed.1
  obtain ⟨prefixRun, body, images⟩ := interpreter (initial small) start loop free back ret step
  exact ⟨s, t, start, prefixRun, body, by
    rw [ite_eq_right depth]
    exact ⟨⟨array, items, pushed⟩, cleanup images .refl endRun⟩⟩

/-- With the selected scripts and sequence bounds alone, Core returns
the independent verdict in the paired model. It accepts exactly when
the depth is legal and the last item casts to true. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Script.scriptCheck .none coins i tx = (decide (tokens.length ≤ 1000) && pushTruth tokens) ∧
      PairedSpend bytes tokens (Script.scriptCheck .none coins i tx) := by
  obtain ⟨eq, runs⟩ := Spend.SequenceFixture.agree_four fit ordered selected spent sig pk
    seq small nonempty limit
  exact ⟨eq, liftRun small runs.2.1⟩

/-- At a selected input of a transaction in a block within the
weight limit, the paired Core result requires no count hypothesis. -/
theorem agree_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    PairedSpend bytes tokens (Script.scriptCheck .none coins i tx) :=
  liftRun small (Spend.SequenceFixture.agree_four_of_weight weight member ordered selected spent
    sig pk seq small nonempty limit).2.1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.initial
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.liftRun
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.agree_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
