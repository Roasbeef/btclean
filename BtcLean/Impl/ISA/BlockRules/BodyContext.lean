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
  * `witnessPart_off`: before segwit the witness rules say that no transaction has witness
    data.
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

/-- The rules for a block at this height. The coinbase has the height from `bip34` on.
Witness data is allowed from `segwit` on, and then the block has a limit on its weight. -/
structure BodyContext (b : BtcLean.Block) (height time bip34 segwit : Nat) : Prop where
  /-- Every transaction is final. -/
  final : ∀ tx ∈ b.txs.val, FinalAt tx height time
  /-- The coinbase starts with the height. -/
  coinbase : bip34 ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig
  /-- The witness commitment is right. Before `segwit` no transaction has witness data. -/
  witness : b.WitnessMalleationChecked segwit height
  /-- The weight is within the limit. -/
  weight : segwit ≤ height → b.WeightWithinLimit

/-- The rules for the witnesses at this height. -/
def WitnessPart (b : BtcLean.Block) (height segwit : Nat) : Prop :=
  b.WitnessMalleationChecked segwit height ∧ (segwit ≤ height → b.WeightWithinLimit)

/-- Before `segwit` the witness rules say that no transaction has witness data. -/
theorem witnessPart_off {height segwit : Nat} (off : ¬segwit ≤ height) :
    WitnessPart b height segwit ↔ ∀ tx ∈ b.txs.val, tx.isSegWit = false := by
  rw [WitnessPart, Block.witnessMalleationChecked_of_lt b (not_le.mp off)]
  exact ⟨fun both => both.1, fun plain => ⟨plain, fun on => absurd on off⟩⟩

/-- The rules that btcd checks behind the header. With `fast` it checks only the witness
rules. -/
def ContextRules : Bool → BtcLean.Block → (height time bip34 segwit : Nat) → Prop
  | true, b, height, _, _, segwit => WitnessPart b height segwit
  | false, b, height, time, bip34, segwit => BodyContext b height time bip34 segwit

/-- btcd checks the rules in this order. -/
theorem bodyContext_parts {height time bip34 segwit : Nat} :
    BodyContext b height time bip34 segwit ↔
      (∀ tx ∈ b.txs.val, FinalAt tx height time) ∧
        (bip34 ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) ∧
          WitnessPart b height segwit :=
  ⟨fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩,
    fun ⟨one, two, three, four⟩ => ⟨one, two, three, four⟩⟩

/-- The rules are those of the consensus model. -/
theorem bodyContext_iff (p : ChainParams) (height : Nat) (previous : List BlockHeader)
    (b : BtcLean.Block) {segwit : Nat} :
    BodyContext b height (lockTimeCutoff p height previous b.header) p.bip34Height segwit ↔
      (blockFinalityRule p).Holds (height, previous, b) ∧
        (coinbaseHeightRule p).Holds (height, b) ∧ WitnessPart b height segwit := by
  have final : (blockFinalityRule p).Holds (height, previous, b) ↔
      ∀ tx ∈ b.txs.val, FinalAt tx height (lockTimeCutoff p height previous b.header) := by
    rw [lockTimeCutoff_eq_timeFor]
    exact forall₂_congr fun tx _ => finalAt_iff
  rw [final]
  exact bodyContext_parts

end BtcLean.Impl.ISA.BlockRules
