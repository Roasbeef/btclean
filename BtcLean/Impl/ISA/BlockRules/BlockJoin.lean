import BtcLean.Consensus.BlockSubsidy
import BtcLean.Impl.ISA.BlockRules.CoinBlock
import BtcLean.Impl.ISA.BlockRules.CoinCosts
import BtcLean.Impl.ISA.BlockRules.CoinInputs
import BtcLean.Impl.ISA.BlockRules.CoinLocks

/-!
  # The rules of btcd's checkConnectBlock over its view

  After the loading of the coins, the function goes over the transactions of a block three times.
  It adds the signature operation costs, it checks the inputs and connects the transaction to the
  view, and it checks the relative lock times. This file says what each loop accepts.

  Checked claims:
  * `CoinTable.connect_some`: a transaction whose inputs are right can be connected.
  * `CoinTable.joins_known`: behind the second loop, the view still has an entry for each coin
    that the block spends, and its height is not above that of the block.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus BtcLean.Script

variable {t t' : CoinTable} {height fees fees' : Nat} {txs : List Tx} {tx : Tx} {o : OutPoint}

/-- The first loop accepts these transactions. Those before have the cost `sum`. -/
def CoinTable.CostsOk (t : CoinTable) (flags : Flags) : List Tx → Nat → Prop
  | [], _ => True
  | tx :: txs, sum => ∃ c, t.costOf? flags tx = some c ∧ sum + c ≤ maxBlockSigOpsCost ∧
      t.CostsOk flags txs (sum + c)

/-- The inputs of a transaction are right. A coinbase transaction has none. -/
def CoinTable.Pays (t : CoinTable) (height : Nat) (tx : Tx) : Prop :=
  tx.Coinbase ∨ t.InputsOk height tx

/-- The fee that btcd adds for a transaction. -/
def CoinTable.feeOf (t : CoinTable) (height : Nat) (tx : Tx) : Nat :=
  if tx.Coinbase then 0 else t.inputFee height tx

/-- The second loop ends with the view `t'` and the sum `fees'`. The transactions before have the
fees `fees`. The sum is a signed number of 64 bits. -/
def CoinTable.Joins (height : Nat) : CoinTable → List Tx → Nat → CoinTable → Nat → Prop
  | t, [], fees, t', fees' => t' = t ∧ fees' = fees
  | t, tx :: txs, fees, t', fees' => t.Pays height tx ∧ fees + t.feeOf height tx < 2 ^ 63 ∧
      ∃ x, t.connectTx? height tx = some x ∧
        Joins height x.1 txs (fees + t.feeOf height tx) t' fees'

/-- The next block may have a transaction with this lock. -/
def LockMet (height time : Nat) (pair : Int × Int) : Prop := pair.1 < height ∧ pair.2 < time

/-- The function accepts the transactions of a block over the view `t`, and `t'` is the view at
the end. The block comes after the headers `l`. The condition `locks` says whether relative lock
times count, and `scripts` says that the scripts are right or that the function skips them. -/
structure CoinTable.JoinsBlock (t : CoinTable) (halving : Nat) (flags : Flags) (locks : Prop)
    (scripts : CoinTable → Prop) (l : List BlockHeader) (txs : List Tx) (t' : CoinTable) :
    Prop where
  /-- The signature operation costs. -/
  costs : t.CostsOk flags txs 0
  /-- The inputs, and the coinbase transaction gets at most the subsidy and the fees. -/
  joins : ∃ fees, CoinTable.Joins l.length t txs 0 t' fees ∧
    fees + blockSubsidy halving l.length < 2 ^ 63 ∧
    ((txs.head?.map Tx.valueOut).getD 0) ≤ fees + blockSubsidy halving l.length
  /-- The relative lock times. -/
  met : locks → ∀ tx ∈ txs, LockMet l.length (medianTimePast l) (t'.lockOf True l tx)
  /-- The scripts. -/
  scripts : scripts t'

/-- A sum exists only if all coins exist. -/
theorem CoinTable.inputSum_some {os : List OutPoint} {n s : Nat}
    (at_ : t.inputSum height os n = some s) : ∀ o ∈ os, (coinOf (t.entry o)).isSome := by
  induction os generalizing n with
  | nil => exact nofun
  | cons o os ih =>
    rw [inputSum] at at_
    cases one : coinOf (t.entry o) with
    | none => rw [one] at at_; cases at_
    | some c =>
      rw [one, Option.bind_some] at at_
      split at at_
      · exact List.forall_mem_cons.mpr ⟨by rw [one]; rfl, ih at_⟩
      · cases at_

/-- The sum stays in range. -/
theorem CoinTable.inputSum_low {os : List OutPoint} {n s : Nat} (low : n ≤ maxMoney)
    (at_ : t.inputSum height os n = some s) : s ≤ maxMoney := by
  induction os generalizing n with
  | nil => exact Option.some.inj at_ ▸ low
  | cons o os ih =>
    rw [inputSum] at at_
    cases one : coinOf (t.entry o) with
    | none => rw [one] at at_; cases at_
    | some c =>
      rw [one, Option.bind_some] at at_
      split at at_
      · next ok => exact ih ok.2 at_
      · cases at_

/-- A fee is in range. -/
theorem CoinTable.Pays.fee_low (h : t.Pays height tx) : t.feeOf height tx ≤ maxMoney := by
  unfold feeOf
  split
  · exact Nat.zero_le _
  · next no =>
    obtain ⟨n, at_, -⟩ := h.resolve_left no
    have := inputSum_low (Nat.zero_le _) at_
    rw [inputFee, at_, Option.getD_some]
    omega

/-- A coin comes from an entry that is not spent. -/
theorem coinOf_some {e : Option CoinEntry} {c : Coin} :
    coinOf e = some c ↔ ∃ x, e = some x ∧ x.spent = false ∧ x.coin = c := by
  cases e with
  | none => simp [coinOf]
  | some x => cases one : x.spent <;> simp [coinOf, one]

/-- The coins of all inputs are in the view. -/
theorem CoinTable.Pays.coins (h : t.Pays height tx) :
    ∀ o ∈ spentBy tx, (coinOf (t.entry o)).isSome := by
  unfold spentBy
  split
  · exact nofun
  · next no =>
    obtain ⟨n, at_, -⟩ := h.resolve_left no
    exact inputSum_some at_

/-- A transaction whose inputs are right can be connected. -/
theorem CoinTable.connect_some (h : t.Pays height tx) : (t.connectTx? height tx).isSome := by
  rw [connectTx?, ite_eq_left]
  · rfl
  · intro o mem
    obtain ⟨c, at_⟩ := Option.isSome_iff_exists.mp (h.coins o mem)
    obtain ⟨x, at_, -⟩ := coinOf_some.mp at_
    rw [at_]
    rfl

/-- The coins of the view come from this height or from below. -/
def CoinTable.Below (t : CoinTable) (height : Nat) : Prop :=
  ∀ o e, t.entry o = some e → e.spent = false → e.coin.provenance.height ≤ height

/-- The view has an entry for the outpoint, and its height is not above this one. -/
def CoinTable.Knows (t : CoinTable) (height : Nat) (o : OutPoint) : Prop :=
  ∃ e, t.entry o = some e ∧ e.coin.provenance.height ≤ height

/-- A spent entry keeps its coin. -/
theorem CoinEntry.spend_coin (e : CoinEntry) : e.spend.coin = e.coin := by
  unfold spend; split <;> rfl

/-- The entry is spent afterwards. -/
theorem CoinEntry.spend_spent (e : CoinEntry) : e.spend.spent = true := by
  unfold spend; split <;> simp_all

/-- Spending makes no coin. -/
theorem CoinTable.Below.spend (h : t.Below height) (o : OutPoint) :
    (t.spend o).Below height := fun x e at_ live => by
  by_cases eq : x = o
  · subst eq
    simp only [entry, CoinTable.spend, Function.update_self, Option.join_some] at at_
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp at_
    rw [CoinEntry.spend_spent] at live
    cases live
  · simp only [entry, CoinTable.spend, Function.update_of_ne eq] at at_
    exact h x e at_ live

/-- Spending keeps the heights. -/
theorem CoinTable.Knows.spend {x : OutPoint} (h : t.Knows height x) (o : OutPoint) :
    (t.spend o).Knows height x := by
  obtain ⟨e, at_, le⟩ := h
  by_cases eq : x = o
  · subst eq
    refine ⟨e.spend, ?_, e.spend_coin ▸ le⟩
    rw [entry, CoinTable.spend, Function.update_self, at_]
    rfl
  · exact ⟨e, by simpa only [entry, CoinTable.spend, Function.update_of_ne eq] using at_, le⟩

/-- A new coin comes from this height. -/
theorem CoinTable.Below.put (h : t.Below height) (o : OutPoint) {c : Coin}
    (le : c.provenance.height ≤ height) : (t.put o c).Below height := fun x e at_ live => by
  unfold CoinTable.put at at_
  split at at_
  · exact h x e at_ live
  · by_cases eq : x = o
    · subst eq
      simp only [entry, Function.update_self, Option.join_some, Option.some.injEq] at at_
      exact at_ ▸ le
    · simp only [entry, Function.update_of_ne eq] at at_
      exact h x e at_ live

/-- A new coin keeps the heights of the other ones. -/
theorem CoinTable.Knows.put {x : OutPoint} (h : t.Knows height x) (o : OutPoint) {c : Coin}
    (le : c.provenance.height ≤ height) : (t.put o c).Knows height x := by
  unfold CoinTable.put
  split
  · exact h
  · by_cases eq : x = o
    · subst eq
      exact ⟨_, by rw [entry, Function.update_self]; rfl, le⟩
    · obtain ⟨e, at_, low⟩ := h
      exact ⟨e, by simpa only [entry, Function.update_of_ne eq] using at_, low⟩

/-- A connected transaction leaves entries for its inputs. -/
theorem CoinTable.connect_known {x : CoinTable × List Coin} (h : t.Pays height tx)
    (below : t.Below height) (at_ : t.connectTx? height tx = some x) :
    x.1.Below height ∧ (∀ o ∈ spentBy tx, x.1.Knows height o) ∧
      ∀ o, t.Knows height o → x.1.Knows height o := by
  rw [connectTx?] at at_
  split at at_
  · cases at_
    dsimp only
    have spends (l : List OutPoint) (t : CoinTable) (below : t.Below height) :
        (t.spendAll l).Below height ∧ ∀ o, t.Knows height o → (t.spendAll l).Knows height o := by
      induction l generalizing t with
      | nil => exact ⟨below, fun _ => id⟩
      | cons o l ih =>
        obtain ⟨one, two⟩ := ih _ (below.spend o)
        exact ⟨one, fun x h => two x (h.spend o)⟩
    have puts (l : List (OutPoint × TxOut)) (t : CoinTable) (below : t.Below height) :
        (t.putAll ⟨height, decide tx.Coinbase⟩ l).Below height ∧
          ∀ o, t.Knows height o →
            (t.putAll ⟨height, decide tx.Coinbase⟩ l).Knows height o := by
      induction l generalizing t with
      | nil => exact ⟨below, fun _ => id⟩
      | cons o l ih =>
        obtain ⟨one, two⟩ := ih _ (below.put o.1 (c := ⟨o.2, height, decide tx.Coinbase⟩)
          (le_refl height))
        exact ⟨one, fun x h => two x (h.put o.1 (c := ⟨o.2, height, _⟩)
          (le_refl height))⟩
    obtain ⟨one, two⟩ := spends (spentBy tx) t below
    obtain ⟨three, four⟩ := puts tx.body.creates _ one
    refine ⟨three, fun o mem => four o (two o ?_), fun o known => four o (two o known)⟩
    obtain ⟨c, coin⟩ := Option.isSome_iff_exists.mp (h.coins o mem)
    obtain ⟨e, entry_, live, -⟩ := coinOf_some.mp coin
    exact ⟨e, entry_, below o e entry_ live⟩
  · cases at_

/-- Behind the second loop, the view still has an entry for each coin that the block spends. -/
theorem CoinTable.joins_known (h : Joins height t txs fees t' fees') (below : t.Below height) :
    (∀ tx ∈ txs, ∀ o ∈ spentBy tx, t'.Knows height o) ∧
      ∀ o, t.Knows height o → t'.Knows height o := by
  induction txs generalizing t fees with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    exact ⟨nofun, fun _ => id⟩
  | cons tx txs ih =>
    obtain ⟨pays, -, x, at_, rest⟩ := h
    obtain ⟨one, two, three⟩ := connect_known pays below at_
    obtain ⟨four, five⟩ := ih rest one
    exact ⟨List.forall_mem_cons.mpr ⟨fun o mem => five o (two o mem), four⟩,
      fun o known => five o (three o known)⟩

end BtcLean.Impl.ISA.BlockRules
