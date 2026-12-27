import BtcLean.Consensus.BlockFinality
import BtcLean.Consensus.BlockStateless
import BtcLean.Consensus.BlockWitness
import BtcLean.Consensus.CoinbaseHeight
import BtcLean.Impl.ISA.BlockRules.Sizes

/-!
  # The rules for a block that depend on the blocks before it

  btcd checks the lock times, the height in the coinbase, the witness commitment and the
  weight in one function. It gets the height and the time for the lock times from the last
  block.

  Checked claims:
  * `finalAt_iff`: the rule for one lock time is `isLockTimeSatisfied`.
  * `bodyContext_parts`: the rules in the order in which btcd checks them.
  * `bodyContext_iff`: with the heights of a network, the rules are those of the consensus
    model.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus

variable {tx : Tx} {b : BtcLean.Block}

/-- The transaction is final for this height and this time. -/
def FinalAt (tx : Tx) (height time : Nat) : Prop :=
  tx.body.lockTime.toNat = 0 ∨
    tx.body.lockTime.toNat < (if tx.body.lockTime.toNat < 500000000 then height else time) ∨
    ∀ x ∈ slots tx, x.input.sequence.toNat = 4294967295

/-- The rule of the consensus model. -/
theorem finalAt_iff {clock : LockTimeClock} {ctx : TxContext} :
    tx.body.isLockTimeSatisfied clock ctx = true ↔
      FinalAt tx ctx.height (ctx.timeFor clock) := by
  rw [TxBody.isLockTimeSatisfied_iff, TxBody.lockTimeSatisfied_iff_core, FinalAt]
  refine or_congr ?_ (or_congr .rfl ?_)
  · exact ⟨fun zero => congrArg UInt32.toNat zero, fun zero => UInt32.toNat_inj.mp zero⟩
  · rw [← slots_inputs]
    simp only [List.forall_mem_map]
    exact forall₂_congr fun x _ => UInt32.toNat_inj.symm

/-- The rules for a block at this height. The coinbase has the height from `bip34` on, and
the witness rules hold from `segwit` on. -/
structure BodyContext (b : BtcLean.Block) (height time bip34 segwit : Nat) : Prop where
  /-- Every transaction is final. -/
  final : ∀ tx ∈ b.txs.val, FinalAt tx height time
  /-- The coinbase starts with the height. -/
  coinbase : bip34 ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig
  /-- The witness commitment is right. -/
  witness : segwit ≤ height → b.WitnessMalleationChecked segwit height
  /-- The weight is within the limit. -/
  weight : segwit ≤ height → b.WeightWithinLimit

/-- The rules for the witnesses hold from the height `segwit` on. -/
def WitnessPart (b : BtcLean.Block) (height segwit : Nat) : Prop :=
  segwit ≤ height → b.WitnessMalleationChecked segwit height ∧ b.WeightWithinLimit

/-- btcd checks the rules in this order. -/
theorem bodyContext_parts {height time bip34 segwit : Nat} :
    BodyContext b height time bip34 segwit ↔
      (∀ tx ∈ b.txs.val, FinalAt tx height time) ∧
        (bip34 ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) ∧
          WitnessPart b height segwit :=
  ⟨fun ⟨one, two, three, four⟩ => ⟨one, two, fun at_ => ⟨three at_, four at_⟩⟩,
    fun ⟨one, two, both⟩ => ⟨one, two, fun at_ => (both at_).1, fun at_ => (both at_).2⟩⟩

/-- The rules are those of the consensus model. -/
theorem bodyContext_iff (p : ChainParams) (height : Nat) (previous : List BlockHeader)
    (b : BtcLean.Block) {segwit : Nat} :
    BodyContext b height (lockTimeCutoff p height previous b.header) p.bip34Height segwit ↔
      (blockFinalityRule p).Holds (height, previous, b) ∧
        (coinbaseHeightRule p).Holds (height, b) ∧
          (segwit ≤ height → b.WitnessMalleationChecked segwit height ∧ b.WeightWithinLimit) := by
  have final : (blockFinalityRule p).Holds (height, previous, b) ↔
      ∀ tx ∈ b.txs.val, FinalAt tx height (lockTimeCutoff p height previous b.header) := by
    rw [lockTimeCutoff_eq_timeFor]
    exact forall₂_congr fun tx _ => finalAt_iff
  rw [final]
  exact bodyContext_parts

end BtcLean.Impl.ISA.BlockRules
