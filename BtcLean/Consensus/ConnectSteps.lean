import BtcLean.Consensus.TxConnects

/-!
# The rules of `ConnectBlock` in one pass over the transactions

`BlockConnects` states each rule of a block over all its transactions. Core has one loop. It checks
a transaction with the coins that the transactions before it have left, adds the fee and the
signature operations to two totals, and stops at the first failure. This module states the rules in
the order of that loop, so that a proof about the machine code can follow it.

Checked claims:

* `TxsPass.cons`, `TxsPass.head`: the rules hold for a list of transactions exactly when the first
  one passes its step and the rules hold for the others afterwards.
* `connect_iff`: the fields of `BlockConnects` about the inputs, the fees, the relative locks, the
  signature operations, the scripts and the coinbase amount are the rules of the loop and the
  amount of the coinbase.
-/

namespace BtcLean.Consensus

open Script

/-- The rules of a block over all its transactions, from a set of coins and two totals on. -/
structure TxsPass (C : ConnectContext) (utxos : UtxoSet) (fees cost : Nat) (txs : List Tx)
    (spent : List (List Coin)) : Prop where
  /-- The coins of all inputs. -/
  found : utxos.blockSpentCoinsCore? C.height txs = some spent
  /-- `CheckTxInputs` for each transaction. -/
  inputs : BlockInputsValidCore utxos C.height txs
  /-- The fees are in range. -/
  fees : fees + blockFees spent txs ≤ maxMoney
  /-- The relative locks. -/
  locks : ∀ entry ∈ txs.zip spent, ¬entry.1.Coinbase → sequenceLocks C.enforce entry.1.body
    (entry.2.map (·.provenance.height)) C.height C.previous = true
  /-- The signature operations are within the limit. -/
  cost : cost + blockSigOpCost (coreSigOpCost C.flags) spent txs ≤ maxBlockSigOpsCost
  /-- The scripts. -/
  scripts : BlockScriptsPass (scriptCheck C.flags) spent txs

variable {C : ConnectContext} {utxos : UtxoSet} {fees cost : Nat} {tx : Tx} {txs : List Tx}
  {coins : List Coin} {spent : List (List Coin)}

/-- `CheckTxInputs` for the first transaction and for the others. -/
theorem blockInputsValidCore_cons {height : Nat} :
    BlockInputsValidCore utxos height (tx :: txs) ↔ (¬tx.Coinbase → tx.InputsValid utxos height) ∧
      BlockInputsValidCore (utxos.applyCore (tx.blockProvenance height) tx.body) height txs := by
  constructor
  · intro all
    exact ⟨fun plain => all 0 (Nat.zero_lt_succ _) plain,
      fun i lt plain => all (i + 1) (Nat.succ_lt_succ lt) plain⟩
  · rintro ⟨first, rest⟩ i lt plain
    cases i with
    | zero => exact first plain
    | succ i => exact rest i (Nat.lt_of_succ_lt_succ lt) plain

/-- No transaction breaks a rule. -/
theorem TxsPass.nil (low : fees ≤ maxMoney) (few : cost ≤ maxBlockSigOpsCost) :
    TxsPass C utxos fees cost [] [] :=
  ⟨rfl, fun i lt => absurd lt (Nat.not_lt_zero i), by simpa [blockFees] using low, by simp,
    by simpa [blockSigOpCost] using few, .nil⟩

/-- The rules hold for a transaction and for the ones after it. -/
theorem TxsPass.cons (one : TxConnects C utxos fees cost tx coins)
    (all : TxsPass C (utxos.applyCore (tx.blockProvenance C.height) tx.body)
      (fees + loopFee coins tx) (cost + coreSigOpCost C.flags coins tx) txs spent) :
    TxsPass C utxos fees cost (tx :: txs) (coins :: spent) := by
  refine ⟨?_, blockInputsValidCore_cons.mpr ⟨one.inputs, all.inputs⟩, ?_, ?_, ?_,
    .cons one.scripts all.scripts⟩
  · rw [UtxoSet.blockSpentCoinsCore?_cons, one.found, Option.bind_some, all.found]
    rfl
  · have := all.fees
    simp only [blockFees, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    omega
  · intro entry mem plain
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one.locks plain
    · exact all.locks entry mem plain
  · have := all.cost
    simp only [blockSigOpCost, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    omega

/-- Then the first transaction passes its step, and the rules hold for the others. -/
theorem TxsPass.head (all : TxsPass C utxos fees cost (tx :: txs) spent) :
    ∃ coins rest, spent = coins :: rest ∧ TxConnects C utxos fees cost tx coins ∧
      TxsPass C (utxos.applyCore (tx.blockProvenance C.height) tx.body)
        (fees + loopFee coins tx) (cost + coreSigOpCost C.flags coins tx) txs rest := by
  obtain ⟨found, inputs, total, locks, ops, scripts⟩ := all
  rw [UtxoSet.blockSpentCoinsCore?_cons, Option.bind_eq_some_iff] at found
  obtain ⟨coins, first, others⟩ := found
  obtain ⟨rest, after, rfl⟩ := Option.map_eq_some_iff.mp others
  obtain ⟨one, each⟩ := blockInputsValidCore_cons.mp inputs
  simp only [blockFees, blockSigOpCost, List.zipWith_cons_cons, List.sum_cons] at total ops
  obtain ⟨script, scripts⟩ := List.forall₂_cons.mp scripts
  refine ⟨coins, rest, rfl, ⟨first, one, by omega, locks (tx, coins) (.head _), by omega, script⟩,
    after, each, ?_, fun entry mem => locks entry (.tail _ mem), ?_, scripts⟩
  · rw [blockFees]
    omega
  · rw [blockSigOpCost]
    omega

/-- The rules of `ConnectBlock` after the check for old outputs, in one place. -/
theorem connect_iff {p : ChainParams} {s : ChainState} {b : Block} :
    ((blockInputsCoreRule s.height).Holds (s.utxos, b) ∧
      (Rule.onCoins (fun _ => blockFeesRule) fun input => input.2.txs.val).Holds
        (connectInput s b) ∧
      (Rule.onCoins (fun s => Rule.contramap
        (fun input => (s.height, s.headers, input.2, input.1)) (sequenceLocksRule p))
        fun input => input.2).Holds (connectInput s b) ∧
      (Rule.onCoins (fun s => connectBlockSigOpCostRule p.scriptFlags s.height)
        fun input => input.2).Holds (connectInput s b) ∧
      (Rule.onCoins (fun s => connectBlockScriptsRule p.scriptFlags s.height)
        fun input => input.2).Holds (connectInput s b) ∧
      (Rule.onCoins (fun s => coinbaseAmountRule p s.height)
        fun input => input.2).Holds (connectInput s b)) ↔
    ∃ spent, TxsPass (.ofBlock p s b) s.utxos 0 0 b.txs.val spent ∧
      coinbaseValueOut b ≤ blockFees spent b.txs.val +
        blockSubsidy p.subsidyHalvingInterval s.height := by
  constructor
  · rintro ⟨inputs, ⟨spent, found, -, fees⟩, ⟨_, other, -, locks⟩, ⟨_, other', -, cost⟩,
      ⟨_, other'', scripts⟩, _, other''', -, amount⟩
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm other) found)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm other') found)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm other'') found)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm other''') found)
    exact ⟨_, ⟨found, inputs, by rwa [Nat.zero_add], locks, by rwa [Nat.zero_add], scripts⟩,
      amount⟩
  · rintro ⟨spent, ⟨found, inputs, fees, locks, cost, scripts⟩, amount⟩
    have aligned := spentCoinsAligned_of_blockSpentCoinsCore? found
    rw [Nat.zero_add] at fees cost
    exact ⟨inputs, ⟨spent, found, aligned.1, fees⟩, ⟨spent, found, aligned, locks⟩,
      ⟨spent, found, aligned.1, cost⟩, ⟨spent, found, scripts⟩, spent, found, aligned.1, amount⟩

end BtcLean.Consensus
