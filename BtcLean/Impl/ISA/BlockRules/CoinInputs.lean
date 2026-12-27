import BtcLean.Consensus.BlockReward
import BtcLean.Consensus.InputsValid
import BtcLean.Impl.ISA.BlockRules.CoinLoad

/-!
  # The input rules of a transaction over btcd's view

  btcd goes over the inputs of a transaction. Each input must have a coin in the view, and the
  coins of a coinbase must be old enough. The sum of the amounts must stay in range after each
  input. The rules of the consensus model look at the whole sum.

  Checked claims:
  * `CoinTable.inputSum_iff`: the sum exists exactly when all coins exist, are mature and have
    amounts in range.
  * `CoinTable.inputsOk_iff`: over a view with the coins of a set, btcd's test is
    `Tx.InputsValid`.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus

/-- btcd adds the amounts of these coins to `n`. There is no result if a check fails. -/
def CoinTable.inputSum (t : CoinTable) (height : Nat) : List OutPoint → Nat → Option Nat
  | [], n => some n
  | o :: os, n => (coinOf (t.entry o)).bind fun c =>
      if c.isMature height ∧ n + c.output.value.toNat ≤ maxMoney then
        t.inputSum height os (n + c.output.value.toNat)
      else none

/-- `CheckTransactionInputs` returns no error. -/
def CoinTable.InputsOk (t : CoinTable) (height : Nat) (tx : Tx) : Prop :=
  ∃ n, t.inputSum height tx.body.spends 0 = some n ∧ tx.valueOut ≤ n

variable {t : CoinTable} {height n s : Nat} {os : List OutPoint} {tx : Tx} {u : UtxoSet}

/-- The sum exists exactly when all coins pass the checks. -/
theorem CoinTable.inputSum_iff {v : OutPoint → Option Coin}
    (same : ∀ o ∈ os, coinOf (t.entry o) = v o) (low : n ≤ maxMoney) :
    t.inputSum height os n = some s ↔ (∀ o ∈ os, ∃ c, v o = some c ∧ c.Mature height) ∧
      s = n + (os.map fun o => ((v o).map fun c => c.output.value.toNat).getD 0).sum ∧
        s ≤ maxMoney := by
  induction os generalizing n with
  | nil =>
    simp only [inputSum, Option.some.injEq, List.not_mem_nil, false_imp_iff, implies_true,
      List.map_nil, List.sum_nil, Nat.add_zero, true_and]
    exact ⟨fun eq => ⟨eq.symm, eq ▸ low⟩, fun h => h.1.symm⟩
  | cons o os ih =>
    rw [inputSum, same o (.head _)]
    cases at_ : v o with
    | none => simp [at_]
    | some c =>
      simp only [Option.bind_some, List.forall_mem_cons, at_, Option.some.injEq,
        exists_eq_left', List.map_cons, Option.map_some, Option.getD_some, List.sum_cons]
      split
      · next ok =>
        rw [ih (fun x mem => same x (.tail _ mem)) ok.2]
        rw [Coin.isMature_iff] at ok
        constructor
        · exact fun ⟨all, eq, le⟩ => ⟨⟨ok.1, all⟩, by omega, le⟩
        · exact fun ⟨all, eq, le⟩ => ⟨all.2, by omega, le⟩
      · next no =>
        refine iff_of_false nofun fun ⟨all, eq, le⟩ => no ⟨Coin.isMature_iff.mpr all.1, ?_⟩
        omega

/-- btcd's test is the one of the consensus model. -/
theorem CoinTable.inputsOk_iff (same : ∀ o ∈ tx.body.spends, coinOf (t.entry o) = u.lookup o) :
    t.InputsOk height tx ↔ tx.InputsValid u height := by
  unfold InputsOk
  simp only [inputSum_iff same (Nat.zero_le _), Nat.zero_add]
  have value : (tx.body.spends.map fun o =>
      ((u.lookup o).map fun c => c.output.value.toNat).getD 0) =
      tx.body.spends.map u.valueAt := rfl
  rw [value]
  constructor
  · rintro ⟨n, ⟨all, rfl, le⟩, cover⟩
    refine ⟨fun o mem => ?_, fun o mem c at_ => ?_, le, cover, by omega⟩
    · obtain ⟨c, at_, -⟩ := all o mem
      exact Finmap.lookup_isSome.mp (by rw [at_]; rfl)
    · obtain ⟨c', at_', mature⟩ := all o mem
      rw [at_] at at_'
      cases at_'
      exact mature
  · intro h
    refine ⟨_, ⟨fun o mem => ?_, rfl, h.input_values_bounded⟩, h.values_cover⟩
    obtain ⟨c, at_⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (h.spends_mem o mem))
    exact ⟨c, at_, h.spends_mature o mem c at_⟩

/-- The fee that `CheckTransactionInputs` returns. -/
def CoinTable.inputFee (t : CoinTable) (height : Nat) (tx : Tx) : Nat :=
  (t.inputSum height tx.body.spends 0).getD 0 - tx.valueOut

end BtcLean.Impl.ISA.BlockRules
