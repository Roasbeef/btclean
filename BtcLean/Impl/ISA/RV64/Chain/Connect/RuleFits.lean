import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.Connect.TxFit

/-!
# The bounds of `ConnectBlock` follow from the block rules

`ConnectBlock` reads transactions that have passed `CheckTransaction` and the limit for the block
weight. So their counts and sizes fit into the machine words.

Checked claims:

* `rule_fits`: a transaction that passes `CheckTransaction` and is not larger than a block fits.
* `block_fits`: so does every transaction of a block that passes `CheckBlock` and the weight limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (checkBlockRule checkBlockRule_check_iff)
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Serialize (Codec)

variable {tx : Tx} {b : BtcLean.Block}

/-- A transaction that passes `CheckTransaction` and is not larger than a block fits. -/
theorem rule_fits (rule : tx.CheckTransaction) (size : (Codec.encode tx).length ≤ 4000000) :
    TxFit tx := by
  obtain ⟨some, -, small, money, once, -⟩ := rule
  have few := few_inputs small
  have legacy := CheckBlock.legacy_bound tx
  have parts := stripped_parts tx
  simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at small
  have output (x : TxOut) (mem : x ∈ tx.body.outputs.val) : outputSize x ≤ 1000000 := by
    have : outputSize x ≤ outputsSize tx.body.outputs.val :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
    omega
  have input (x : TxIn) (mem : x ∈ tx.body.inputs.val) : inputSize x ≤ 1000000 := by
    have : inputSize x ≤ inputsSize tx.body.inputs.val :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
    omega
  refine {
    some := List.length_pos_iff.mpr some
    many := by unfold largeLimit; omega
    count := ?_
    short := fun x mem => ?_
    amounts := fun x mem same => ?_
    once := once
    outputs := money
    sigs := fun x mem => ?_
    items := fun stack mem => ?_
    legacy := by omega
    hash := fun coins => ?_
    witness := fun flags coins => ?_ }
  · have each (xs : List TxOut) : xs.length ≤ outputsSize xs := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
        change xs.length + 1 ≤ outputSize x + outputsSize xs
        unfold outputSize
        omega
    have := each tx.body.outputs.val
    omega
  · have := output x mem
    unfold outputSize packedSize at this
    unfold scriptLimit
    omega
  · have : x.value.toNat ≤ (tx.body.outputs.val.map fun output => output.value.toNat).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
    unfold Tx.TotalOutputValueLeMaxMoney Consensus.maxMoney at money
    have value := congrArg BitVec.toNat same
    change x.value.toNat = 18446744073709551615 at value
    omega
  · have := input x mem
    unfold inputSize packedSize at this
    unfold largeLimit
    omega
  · have one : 1 + 20 * lastSize stack ≤
        ((witnessStacks tx).map fun stack => 1 + 20 * lastSize stack).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
    have := lastItems_size (tx := tx)
    change lastSize stack ≤ largeLimit
    unfold largeLimit
    omega
  · have := redeem_bound (tx := tx) (coins := coins)
    omega
  · have := witness_bound (tx := tx) (flags := flags) (coins := coins)
    omega

/-- Every transaction of a checked block fits. -/
theorem block_fits (pass : checkBlockRule.check b = true) (weight : b.WeightWithinLimit) :
    ∀ tx ∈ b.txs.val, TxFit tx := by
  intro tx mem
  refine rule_fits (((checkBlockRule_check_iff b).mp pass).2.2.2.1 tx mem) ?_
  have : (Codec.encode tx).length ≤ (b.txs.val.map fun tx => (Codec.encode tx).length).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
  have size := Block.size_eq b
  unfold Block.WeightWithinLimit Block.weight Consensus.maxBlockWeight at weight
  omega

end BtcLean.Impl.ISA.RV64.Chain
