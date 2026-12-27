import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The witness rule in the terms of Core's code on RV64

  Checked claims:
  * `rule_plain`: without a commitment the rule is about the flags of the transactions.
  * `committed_iff`: with a commitment the rule is about one witness item and one hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.BitcoinCore
open BtcLean.Script

variable {b : BtcLean.Block} {segwit height k : Nat} {tx : Tx} {xs : List Tx}

/-- The block does not need a commitment or it has none. -/
theorem rule_plain (none : segwit ≤ height → b.witnessCommitmentIndex = -1) :
    b.WitnessMalleationChecked segwit height ↔ ∀ y ∈ b.txs.val, y.isSegWit = false := by
  unfold Block.WitnessMalleationChecked
  rw [ite_eq_right]
  rintro ⟨wanted, some⟩
  exact (b.recordedWitnessCommitment?_isSome_iff.mp some) (none wanted)

/-- The block needs a commitment. -/
theorem rule_wanted (wanted : segwit ≤ height) :
    b.WitnessMalleationChecked segwit height ↔ Committed b := by
  unfold Committed Block.WitnessMalleationChecked
  simp only [wanted, Nat.le_refl]

/-- The reserved value is the only item of the first witness stack. -/
theorem reserved_iff (some : tx.body.inputs.val ≠ []) (v : Bytes 32) :
    tx.witnessReservedValue? = Option.some v ↔ tx.inputWitness 0 = [v.val] := by
  cases tx with
  | legacy => simp [Tx.witnessReservedValue?, Tx.inputWitness]
  | empty => simp [Tx.witnessReservedValue?, Tx.inputWitness]
  | segwit _ ins _ _ _ =>
    obtain ⟨_ | ⟨x, l⟩, bound⟩ := ins
    · simp [Tx.body] at some
    simp only [Tx.witnessReservedValue?, Tx.inputWitness, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rcases x.witness.val with _ | ⟨y, _ | ⟨z, ys⟩⟩
    · simp
    · simp only [Bytes.ofListExact?_eq_some_iff, List.map_cons, List.map_nil, List.cons.injEq,
        and_true]
      exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ v.length_val, h.symm⟩⟩
    · simp

/-- The bytes that an output records. -/
theorem recorded_iff {x : TxOut} (good : x.isCoreWitnessCommitment = true) (c : Bytes 32) :
    x.witnessCommitment? = some c ↔ c.val = (x.scriptPubKey.code.val.drop 6).take 32 := by
  have := x.witnessCommitment?_isSome_iff.mpr good
  unfold TxOut.witnessCommitment? at this ⊢
  split at this
  · rename_i head
    rw [Bytes.ofListExact?_isSome_iff] at this
    simp [head, Bytes.ofListExact?_eq_some_iff, this]
  · simp at this

/-- The rule for a block whose commitment is in the output `k` of the first transaction. -/
theorem committed_iff (txs : b.txs.val = tx :: xs) (lt : k < tx.body.outputs.val.length)
    (scan : witnessCommitmentScan (-1) 0 tx.body.outputs.val = k)
    (good : tx.body.outputs.val[k].isCoreWitnessCommitment = true)
    (some : tx.body.inputs.val ≠ []) :
    Committed b ↔ ∃ v : Bytes 32, tx.inputWitness 0 = [v.val] ∧
      (witnessCommitment b.witnessRoot v).val =
        (tx.body.outputs.val[k].scriptPubKey.code.val.drop 6).take 32 := by
  have index : b.witnessCommitmentIndex = k := by
    simp only [Block.witnessCommitmentIndex, txs]
    exact scan
  have recorded : b.recordedWitnessCommitment? = tx.body.outputs.val[k].witnessCommitment? := by
    rw [← b.coreWitnessCommitment?_eq]
    simp only [Block.coreWitnessCommitment?, txs, scan]
    rw [ite_eq_right (by omega)]
    simp [List.getElem?_eq_getElem lt]
  have there : b.recordedWitnessCommitment?.isSome :=
    b.recordedWitnessCommitment?_isSome_iff.mpr (by omega)
  unfold Committed Block.WitnessMalleationChecked
  rw [ite_eq_left ⟨Nat.le_refl 0, there⟩]
  unfold Block.witnessCommits
  have reserved : b.witnessReservedValue? = tx.witnessReservedValue? := by
    simp [Block.witnessReservedValue?, txs]
  rw [reserved, recorded]
  simp only [reserved_iff some, recorded_iff good]

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
