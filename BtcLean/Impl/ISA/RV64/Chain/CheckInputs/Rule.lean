import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Regs

/-!
# The faults of a transaction and the Lean rule

Checked claims:

* `fee_valid`: a transaction without a fault satisfies `Tx.InputsValid`.
* `fee_invalid`: a transaction with a fault does not.
* `fee_found`: a transaction that satisfies the rule has coins, and the fee of `CheckTxInputs` is
  the fee of the loop in `ConnectBlock`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- A transaction without a fault passes the Lean rule. -/
theorem fee_valid (all : (tx.inputCoins? utxos).isSome = true) (plain : ¬tx.Coinbase)
    (cover : tx.valueOut ≤ firstValue utxos tx tx.body.inputs.val.length)
    (low : firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney)
    (mature : FirstMature utxos tx height tx.body.inputs.val.length) :
    tx.InputsValid utxos height := by
  have size : tx.body.spends.length = tx.body.inputs.val.length := by
    rw [TxBody.spends, List.length_map]
  have sum : firstValue utxos tx tx.body.inputs.val.length =
      (tx.body.spends.map utxos.valueAt).sum := by
    rw [firstValue, ← size, List.take_length]
  have each {o : OutPoint} (mem : o ∈ tx.body.spends) :
      ∃ j, ∃ lt : j < tx.body.inputs.val.length, tx.body.inputs.val[j].prevout = o := by
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
    exact ⟨j, size ▸ lt, by simp [TxBody.spends]⟩
  rw [sum] at cover low
  refine ⟨fun o mem => ?_, fun o mem coin found => ?_, low, cover, (Nat.sub_le _ _).trans low⟩
  · obtain ⟨j, lt, rfl⟩ := each mem
    obtain ⟨coin, found⟩ := each_found all plain lt
    exact Finmap.lookup_isSome.mp (by rw [found]; rfl)
  · obtain ⟨j, lt, rfl⟩ := each mem
    exact mature j lt lt coin found

/-- A transaction with a fault breaks the Lean rule. -/
theorem fee_invalid {fault : FeeFault} (fails : fault.Fails tx utxos height)
    (plain : ¬tx.Coinbase) : ¬tx.InputsValid utxos height := by
  have size : tx.body.spends.length = tx.body.inputs.val.length := by
    rw [TxBody.spends, List.length_map]
  have sum : firstValue utxos tx tx.body.inputs.val.length =
      (tx.body.spends.map utxos.valueAt).sum := by
    rw [firstValue, ← size, List.take_length]
  have member {j : Nat} (lt : j < tx.body.inputs.val.length) :
      tx.body.inputs.val[j].prevout ∈ tx.body.spends :=
    List.mem_map.mpr ⟨_, List.getElem_mem lt, rfl⟩
  intro valid
  cases fault with
  | missing =>
    have held := all_held plain fun j lt _ =>
      Finmap.lookup_isSome.mpr (valid.spends_mem _ (member lt))
    rw [show (tx.inputCoins? utxos).isSome = false from fails] at held
    cases held
  | immature => exact fails fun j lt _ coin found => valid.spends_mature _ (member lt) coin found
  | range => exact fails (sum ▸ valid.input_values_bounded)
  | below => exact Nat.not_lt.mpr valid.values_cover (sum ▸ fails)

/-- A valid transaction has its coins. Its fee is what the loop over the block adds. -/
theorem fee_found (valid : tx.InputsValid utxos height) (plain : ¬tx.Coinbase) : ∃ coins,
    tx.inputCoins? utxos = some coins ∧
      firstValue utxos tx tx.body.inputs.val.length - tx.valueOut =
        Consensus.loopFee coins tx ∧ Consensus.loopFee coins tx ≤ Consensus.maxMoney := by
  have size : tx.body.spends.length = tx.body.inputs.val.length := by
    rw [TxBody.spends, List.length_map]
  obtain ⟨coins, found⟩ := Option.isSome_iff_exists.mp (all_held plain fun j lt _ =>
    Finmap.lookup_isSome.mpr (valid.spends_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem lt, rfl⟩)))
  rw [Tx.inputCoins?, ite_eq_right plain] at found
  have fee : firstValue utxos tx tx.body.inputs.val.length - tx.valueOut =
      Consensus.loopFee coins tx := by
    rw [Consensus.loopFee, ite_eq_right plain, Consensus.txFee, Tx.spentCoins?_coinsValue found,
      firstValue, ← size, List.take_length]
  refine ⟨coins, by rwa [Tx.inputCoins?, ite_eq_right plain], fee, ?_⟩
  rw [← fee, firstValue, ← size, List.take_length]
  exact (Nat.sub_le _ _).trans valid.input_values_bounded

end BtcLean.Impl.ISA.RV64.Chain
