import BtcLean.Consensus.SequenceLocks
import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # Relative lock times over btcd's view

  btcd goes over the inputs of a transaction and reads the heights of the coins from the view.
  The view keeps the entry of a coin when it is spent.

  Checked claims:
  * `CoinTable.locks_eq`: the loop computes the pair of `calculateSequenceLocks` for the heights
    in the view.
  * `CoinTable.lockOf_off`: there is no lock before the deployment and for old transactions.
  * `step_low`: both numbers of the pair stay small.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus

/-- The height in the entry of an outpoint. -/
def CoinTable.heightAt (t : CoinTable) (o : OutPoint) : Nat :=
  ((t.entry o).map fun c => c.coin.provenance.height).getD 0

/-- The loop goes over these inputs. -/
def CoinTable.locks (t : CoinTable) (ancestorTime : Nat → Nat) (inputs : List TxIn)
    (pair : Int × Int) : Int × Int :=
  inputs.foldl (fun pair x => sequenceLockStep ancestorTime pair (x, t.heightAt x.prevout)) pair

/-- The lock that btcd computes for a transaction in the block after the headers `l`. -/
def CoinTable.lockOf (t : CoinTable) (on : Prop) [Decidable on] (l : List BlockHeader) (tx : Tx) :
    Int × Int :=
  if tx.Coinbase then (-1, -1)
  else calculateSequenceLocks (decide on) tx.body (tx.body.spends.map t.heightAt)
    (ancestorMedianTimePast l.length l)

variable {t : CoinTable} {time : Nat → Nat} {inputs : List TxIn} {pair : Int × Int}

/-- The loop computes the pair of the consensus model. -/
theorem CoinTable.locks_eq {body : TxBody} (version : 2 ≤ body.version.toNat) :
    calculateSequenceLocks true body (body.spends.map t.heightAt) time =
      t.locks time body.inputs.val (-1, -1) := by
  unfold calculateSequenceLocks CoinTable.locks TxBody.spends
  rw [ite_eq_left (by simpa using version), List.map_map,
    ← List.map_prod_left_eq_zip, List.foldl_map]
  rfl

/-- There is no lock before the deployment and for old transactions. -/
theorem CoinTable.lockOf_off {on : Prop} [Decidable on] {l : List BlockHeader} {tx : Tx}
    (off : tx.Coinbase ∨ ¬on ∨ tx.body.version.toNat < 2) : t.lockOf on l tx = (-1, -1) := by
  unfold CoinTable.lockOf
  split
  · rfl
  · next no =>
    refine calculateSequenceLocks_of_not_enforced ?_ _ _
    rcases off with yes | off | old
    · exact absurd yes no
    · exact .inl (by simpa using off)
    · exact .inr old

/-- Otherwise the loop computes it. -/
theorem CoinTable.lockOf_on {on : Prop} [Decidable on] {l : List BlockHeader} {tx : Tx}
    (yes : on) (new : 2 ≤ tx.body.version.toNat) (no : ¬tx.Coinbase) :
    t.lockOf on l tx =
      t.locks (ancestorMedianTimePast l.length l) tx.body.inputs.val (-1, -1) := by
  unfold CoinTable.lockOf
  rw [ite_eq_right no, decide_eq_true yes, CoinTable.locks_eq new]

/-- One input keeps the numbers small. -/
theorem step_low {x : TxIn} {height : Nat} (times : ∀ a, time a < 2 ^ 32)
    (low : height + 65536 ≤ 2 ^ 31) (one : -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31)
    (two : -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33) :
    let next := sequenceLockStep time pair (x, height)
    (-1 ≤ next.1 ∧ next.1 < 2 ^ 31) ∧ -1 ≤ next.2 ∧ next.2 < 2 ^ 33 := by
  have value : relativeLockValue x.sequence ≤ 65535 := by
    unfold relativeLockValue
    rw [UInt32.toNat_and]
    exact Nat.and_le_right
  have clock := times (height - 1)
  dsimp only
  unfold sequenceLockStep relativeLockSeconds
  rw [Nat.shiftLeft_eq]
  simp only [sequenceLockTimeGranularity]
  split
  · exact ⟨one, two⟩
  split
  · refine ⟨one, ?_⟩
    dsimp only
    omega
  · refine ⟨?_, two⟩
    dsimp only
    omega

end BtcLean.Impl.ISA.BlockRules
