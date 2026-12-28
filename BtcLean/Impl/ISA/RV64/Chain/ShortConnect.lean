import BtcLean.Impl.ISA.BlockRules.CoinBlock
import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Impl.ISA.RV64.Chain.BtcdCostRest
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach

/-!
  # Short scripts behind a transaction

  The function for the signature operation costs needs short scripts in the coins that a
  transaction spends. btcd connects the transactions before it one by one.

  Checked claims:
  * `coinOf_connect`: a coin behind a transaction is one from before or one of its outputs.
  * `ShortSpends.connect`: the scripts stay short.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BlockRules

variable {t : CoinTable} {o : OutPoint} {c : Coin} {height : Nat} {tx tx' : Tx}
  {x : CoinTable × List Coin}

/-- Spending adds no coin. -/
theorem coinOf_spendAll {l : List OutPoint} (at_ : coinOf ((t.spendAll l).entry o) = some c) :
    coinOf (t.entry o) = some c := by
  induction l generalizing t with
  | nil => exact at_
  | cons a l ih =>
    have at_ := ih at_
    by_cases eq : o = a
    · subst eq
      cases entry : t.entry o with
      | none => simp [CoinTable.spend, CoinTable.entry, coinOf] at at_ entry; simp [entry] at at_
      | some e =>
        rw [CoinTable.spend_entry entry] at at_
        have gone : e.spend.spent = true := by unfold CoinEntry.spend; split <;> simp_all
        simp [CoinTable.entry, coinOf, gone] at at_
    · simpa [CoinTable.spend, CoinTable.entry, Function.update_of_ne eq] using at_

/-- A new coin is one of the list. -/
theorem coinOf_putAll {provenance : Provenance} {l : List (OutPoint × TxOut)}
    (at_ : coinOf ((t.putAll provenance l).entry o) = some c) :
    coinOf (t.entry o) = some c ∨ ∃ y ∈ l, c.output = y.2 := by
  induction l generalizing t with
  | nil => exact .inl at_
  | cons a l ih =>
    rcases ih at_ with one | ⟨y, mem, eq⟩
    · change coinOf ((t.put a.1 ⟨a.2, provenance⟩).entry o) = some c at one
      unfold CoinTable.put at one
      split at one
      · exact .inl one
      · by_cases eq : o = a.1
        · subst eq
          have new : coinOf (some (some (⟨⟨a.2, provenance⟩, false, true, true⟩ : CoinEntry)) :
              Option (Option CoinEntry)).join = some c := by
            simpa only [CoinTable.entry, Function.update_self] using one
          exact .inr ⟨a, .head _, congrArg Coin.output (Option.some.inj new).symm⟩
        · exact .inl (by simpa [CoinTable.entry, Function.update_of_ne eq] using one)
    · exact .inr ⟨y, .tail _ mem, eq⟩

/-- A coin behind a transaction is one from before or one of its outputs. -/
theorem coinOf_connect (at_ : t.connectTx? height tx = some x)
    (coin : coinOf (x.1.entry o) = some c) :
    coinOf (t.entry o) = some c ∨ c.output ∈ tx.body.outputs.val := by
  rw [CoinTable.connectTx?] at at_
  split at at_
  · cases at_
    rcases coinOf_putAll coin with one | ⟨y, mem, eq⟩
    · exact .inl (coinOf_spendAll one)
    · obtain ⟨z, at_z, rfl⟩ := List.mem_map.mp mem
      exact .inr (eq ▸ List.fst_mem_of_mem_zipIdx at_z)
  · cases at_

/-- The scripts that a transaction spends stay short. -/
theorem ShortSpends.connect (h : ShortSpends t tx') (bounded : Bounded tx)
    (at_ : t.connectTx? height tx = some x) : ShortSpends x.1 tx' where
  coins := fun slot mem c coin => (coinOf_connect at_ coin).elim (h.coins slot mem c)
    (bounded.2.2.2 _)
  items := h.items

end BtcLean.Impl.ISA.RV64.Chain
