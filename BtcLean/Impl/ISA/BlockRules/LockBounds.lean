import BtcLean.Impl.ISA.BlockRules.BlockJoin

/-!
  # The size of relative lock times

  Checked claims:
  * `CoinTable.lockOf_low`: both numbers of a lock stay small.
  * `medianTime_low`: a median time is an unsigned number of 32 bits.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus

/-- A median time is one of the times of the blocks. -/
theorem medianTime_low (l : List BlockHeader) : medianTimePast l < 2 ^ 32 := by
  rcases l with _ | ⟨h, l⟩
  · decide
  · obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h :: l) (by simp)
    exact eq ▸ x.time.toNat_lt

/-- The loop over the inputs keeps the numbers small. -/
theorem CoinTable.locks_low {t : CoinTable} {time : Nat → Nat} {xs : List TxIn} {pair : Int × Int}
    (times : ∀ a, time a < 2 ^ 32) (low : ∀ x ∈ xs, t.heightAt x.prevout + 65536 ≤ 2 ^ 31)
    (one : -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31) (two : -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33) :
    let next := t.locks time xs pair
    (-1 ≤ next.1 ∧ next.1 < 2 ^ 31) ∧ -1 ≤ next.2 ∧ next.2 < 2 ^ 33 := by
  induction xs generalizing pair with
  | nil => exact ⟨one, two⟩
  | cons x xs ih =>
    obtain ⟨one, two⟩ := step_low (x := x) times (low x (.head _)) one two
    exact ih (fun y mem => low y (.tail _ mem)) one two

/-- The two numbers of a lock stay small if the heights of the coins do. -/
theorem CoinTable.lockOf_low {t : CoinTable} {on : Prop} [Decidable on] {l : List BlockHeader}
    {tx : Tx} (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, t.heightAt o + 65536 ≤ 2 ^ 31) :
    let pair := t.lockOf on l tx
    (-1 ≤ pair.1 ∧ pair.1 < 2 ^ 31) ∧ -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33 := by
  dsimp only
  by_cases off : tx.Coinbase ∨ ¬on ∨ tx.body.version.toNat < 2
  · rw [lockOf_off off]
    decide
  push Not at off
  obtain ⟨no, yes, new⟩ := off
  rw [lockOf_on yes (by omega) no, locks]
  exact locks_low (fun a => medianTime_low _)
    (fun x mem => known no _ (List.mem_map_of_mem mem)) (by decide) (by decide)

end BtcLean.Impl.ISA.BlockRules
