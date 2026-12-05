import BtcLean.Chainstate.Apply
import BtcLean.Consensus.CoinbaseStateless

/-!
  # The coins each transaction of a block spends

  `Consensus/BlockScripts.lean` takes the coins spent by each transaction of
  a block as an input. This module computes that input from the UTXO set
  before the block. Bitcoin Core v28.0's `ConnectBlock`
  (`src/validation.cpp`) checks, for every transaction that is not a
  coinbase, that its inputs are in the coins view (`:2622`,
  `Consensus::CheckTxInputs`, which fails with `bad-txns-inputs-missingorspent`
  otherwise) and reads the spent coins from that view in `CheckInputScripts`
  (`:2664`). After each transaction it calls `UpdateCoins` (`:2679`), so a
  transaction sees the outputs of the earlier transactions of the same block
  and no longer sees the coins they spent. Here the set is threaded through
  the transactions in order with the uniform action `UtxoSet.apply` of
  `Chainstate/Apply.lean`; there is no second UTXO model.

  A transaction with the coinbase shape (`Tx.Coinbase`, Core's
  `IsCoinBase`) spends no coin, so its list is empty and nothing is looked
  up for it; `ConnectBlock` skips such transactions in the same loop. Every
  other transaction must find every input's outpoint in the current set: a
  single missing outpoint makes the whole computation return `none`, so no
  input is ever dropped.

  The created coins are stamped with the block's height and with the
  coinbase-shape flag of the transaction that creates them, as Core's
  `AddCoins` does (`src/coins.cpp:121-128`, `fCoinbase = tx.IsCoinBase()`). Only the
  outputs matter to the script rule; the provenance is carried so that the
  coins are the ones the set would hold.

  Checked claims:
  * `Tx.spentCoins?_eq_some_iff`: the lookup of a transaction's inputs
    succeeds with a coin list exactly when that list has one coin per input
    and each coin is the set's entry at the input's outpoint.
  * `Tx.spentCoins?_eq_none_iff`: the lookup fails exactly when some input
    names an outpoint that is not in the set.
  * `UtxoSet.blockSpentCoins?_eq_some_iff`: the computation succeeds with a
    list of coin lists exactly when there is one list per transaction, the
    list of a coinbase-shaped transaction is empty, and the list of every
    other transaction is the lookup of its inputs in the set as updated by
    the transactions before it.
  * `UtxoSet.blockSpentCoins?_eq_none_iff`: the computation fails exactly
    when some transaction that is not coinbase-shaped has an input whose
    outpoint is missing from the set as updated by the transactions before
    it.
-/

namespace BtcLean

/-- The coins a transaction's inputs spend, in input order, looked up in
`utxos`; `none` when any input's outpoint is not in the set. Unlike
`Tx.spentCoins`, which drops missing coins, this keeps the coin list aligned
with the inputs or fails. -/
def Tx.spentCoins? (tx : Tx) (utxos : UtxoSet) : Option (List Coin) :=
  tx.body.spends.mapM utxos.lookup

/-- The provenance `ConnectBlock` stamps on the outputs of a transaction
applied at `height`: that height, and whether the transaction has the
coinbase shape. -/
def Tx.blockProvenance (tx : Tx) (height : Nat) : Provenance :=
  ⟨height, decide tx.Coinbase⟩

/-- The coins `ConnectBlock` looks up for a transaction in `utxos`: none
for a coinbase-shaped transaction, and otherwise the lookup of its inputs
(`Tx.spentCoins?`). -/
def Tx.inputCoins? (tx : Tx) (utxos : UtxoSet) : Option (List Coin) :=
  if tx.Coinbase then some [] else tx.spentCoins? utxos

/-- Apply transactions to the set in order, each at `height` with its
`Tx.blockProvenance`. Guard-free, like `UtxoSet.apply`. -/
def UtxoSet.applyTxs (utxos : UtxoSet) (height : Nat) (txs : List Tx) : UtxoSet :=
  txs.foldl (fun view tx => view.apply (tx.blockProvenance height) tx.body) utxos

/-- The coins a block's transactions spend, one list per transaction, from
the set before the block: a coinbase-shaped transaction spends nothing,
every other transaction spends the lookup of its inputs in the set as
updated by the transactions before it. `none` when any of those lookups
fails. -/
def UtxoSet.blockSpentCoins? (utxos : UtxoSet) (height : Nat) :
    List Tx → Option (List (List Coin))
  | [] => some []
  | tx :: txs =>
    (tx.inputCoins? utxos).bind fun coins =>
      ((utxos.apply (tx.blockProvenance height) tx.body).blockSpentCoins? height txs).map
        (coins :: ·)

/-- Looking up a transaction's inputs succeeds with `coins` exactly when
`coins` has one coin per input, and each coin is the set's entry at the
outpoint the corresponding input names. -/
theorem Tx.spentCoins?_eq_some_iff {tx : Tx} {utxos : UtxoSet} {coins : List Coin} :
    tx.spentCoins? utxos = some coins ↔
      List.Forall₂ (fun input coin => utxos.lookup input.prevout = some coin)
        tx.body.inputs.val coins := by
  unfold spentCoins? TxBody.spends
  induction tx.body.inputs.val generalizing coins with
  | nil => cases coins <;> simp
  | cons input inputs ih =>
    cases coins with
    | nil =>
      simp only [List.map_cons, List.mapM_cons, List.forall₂_nil_right_iff,
        reduceCtorEq, iff_false]
      cases utxos.lookup input.prevout <;> cases List.mapM utxos.lookup
        (inputs.map fun input => input.prevout) <;> simp
    | cons coin coins =>
      rw [List.forall₂_cons, ← ih]
      simp only [List.map_cons, List.mapM_cons]
      cases utxos.lookup input.prevout <;> cases List.mapM utxos.lookup
        (inputs.map fun input => input.prevout) <;> simp


/-- Looking up a transaction's inputs fails exactly when some input names an
outpoint that is not in the set. -/
theorem Tx.spentCoins?_eq_none_iff {tx : Tx} {utxos : UtxoSet} :
    tx.spentCoins? utxos = none ↔ ∃ input ∈ tx.body.inputs.val, input.prevout ∉ utxos := by
  unfold spentCoins? TxBody.spends
  induction tx.body.inputs.val with
  | nil => simp
  | cons input inputs ih =>
    simp only [List.map_cons, List.mapM_cons, List.mem_cons, exists_eq_or_imp,
      ← Finmap.lookup_eq_none] at ih ⊢
    rw [← ih]
    cases utxos.lookup input.prevout <;> cases List.mapM utxos.lookup
      (inputs.map fun input => input.prevout) <;> simp

/-- The coins looked up for a transaction are missing exactly when it does
not have the coinbase shape and the lookup of its inputs fails. -/
theorem Tx.inputCoins?_eq_none_iff {tx : Tx} {utxos : UtxoSet} :
    tx.inputCoins? utxos = none ↔ ¬ tx.Coinbase ∧ tx.spentCoins? utxos = none := by
  unfold inputCoins?
  split_ifs with h <;> simp [h]

/-- Applying a transaction followed by others is applying the others to the
set the first one produces. -/
theorem UtxoSet.applyTxs_cons (utxos : UtxoSet) (height : Nat) (tx : Tx) (txs : List Tx) :
    utxos.applyTxs height (tx :: txs)
      = (utxos.apply (tx.blockProvenance height) tx.body).applyTxs height txs := rfl

/-- The computation on a nonempty list looks up the first transaction's
coins in the set, then continues on the rest from the set that transaction
produces. -/
theorem UtxoSet.blockSpentCoins?_cons (utxos : UtxoSet) (height : Nat) (tx : Tx)
    (txs : List Tx) :
    utxos.blockSpentCoins? height (tx :: txs) =
      (tx.inputCoins? utxos).bind fun coins =>
        ((utxos.apply (tx.blockProvenance height) tx.body).blockSpentCoins? height txs).map
          (coins :: ·) := rfl

/-- The computation succeeds with `spentCoins` exactly when there is one
coin list per transaction and, for every index `i`, the list at `i` is what
`Tx.inputCoins?` gives for transaction `i` in the set after applying the
first `i` transactions: empty for a coinbase-shaped transaction, and
otherwise the lookup of its inputs. -/
theorem UtxoSet.blockSpentCoins?_eq_some_iff {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} {spentCoins : List (List Coin)} :
    utxos.blockSpentCoins? height txs = some spentCoins ↔
      spentCoins.length = txs.length ∧
        ∀ i (hcoins : i < spentCoins.length) (htxs : i < txs.length),
          txs[i].inputCoins? (utxos.applyTxs height (txs.take i)) = some spentCoins[i] := by
  induction txs generalizing utxos spentCoins with
  | nil => cases spentCoins <;> simp [blockSpentCoins?]
  | cons tx txs ih =>
    rw [blockSpentCoins?_cons, Option.bind_eq_some_iff]
    simp only [Option.map_eq_some_iff]
    cases spentCoins with
    | nil => simp
    | cons coins rest =>
      simp only [List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨c, hc, r, hr, rfl, rfl⟩
        obtain ⟨hlen, hall⟩ := ih.mp hr
        refine ⟨hlen, fun i hi₁ hi₂ => ?_⟩
        cases i with
        | zero => simpa [applyTxs] using hc
        | succ i =>
          simpa [applyTxs_cons] using hall i (by simpa using hi₁) (by simpa using hi₂)
      · rintro ⟨hlen, hall⟩
        refine ⟨coins, by simpa [applyTxs] using hall 0 (by simp) (by simp), rest,
          ih.mpr ⟨hlen, fun i hi₁ hi₂ => ?_⟩, rfl, rfl⟩
        have h := hall (i + 1) (by simpa using hi₁) (by simpa using hi₂)
        simp only [List.getElem_cons_succ, List.take_succ_cons, applyTxs_cons] at h
        exact h

/-- The computation fails exactly when some transaction `i` that does not
have the coinbase shape has an input whose outpoint is missing from the set
after applying the first `i` transactions. -/
theorem UtxoSet.blockSpentCoins?_eq_none_iff {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} :
    utxos.blockSpentCoins? height txs = none ↔
      ∃ i, ∃ htxs : i < txs.length, ¬ txs[i].Coinbase ∧
        ∃ input ∈ txs[i].body.inputs.val,
          input.prevout ∉ utxos.applyTxs height (txs.take i) := by
  simp only [← Tx.spentCoins?_eq_none_iff, ← Tx.inputCoins?_eq_none_iff]
  induction txs generalizing utxos with
  | nil => simp [blockSpentCoins?]
  | cons tx txs ih =>
    rw [blockSpentCoins?_cons, Option.bind_eq_none_iff]
    simp only [Option.map_eq_none_iff, ih]
    constructor
    · intro h
      cases hown : tx.inputCoins? utxos with
      | none => exact ⟨0, by simp, by simpa [applyTxs] using hown⟩
      | some c =>
        obtain ⟨i, hi, hnone⟩ := h c hown
        exact ⟨i + 1, by simpa using hi, by simpa [applyTxs_cons] using hnone⟩
    · rintro ⟨i, hi, hnone⟩ c hc
      cases i with
      | zero => simp [applyTxs, hc] at hnone
      | succ i => exact ⟨i, by simpa using hi, by simpa [applyTxs_cons] using hnone⟩

end BtcLean
