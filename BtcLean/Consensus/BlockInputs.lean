import BtcLean.Consensus.ApplyChecked
import BtcLean.Consensus.InputsValid
import BtcLean.Consensus.BlockReward
/-!
  # The input checks of a block

  Bitcoin Core v28.0's `ConnectBlock` (`src/validation.cpp:2618-2633`) runs
  `Consensus::CheckTxInputs` (`src/consensus/tx_verify.cpp:164-205`) for
  every transaction that is not a coinbase, against the coins view as
  updated by the transactions before it in the block:

  * `bad-txns-inputs-missingorspent`: every input's outpoint is in the view;
  * `bad-txns-premature-spend-of-coinbase`: every spent coinbase coin is at
    least `COINBASE_MATURITY` blocks deep;
  * `bad-txns-inputvalues-outofrange`: the input values stay in
    `MoneyRange`;
  * `bad-txns-in-belowout`: the inputs cover the outputs;
  * `bad-txns-fee-outofrange`: the fee stays in `MoneyRange`.

  `Tx.InputsValid` (`Consensus/InputsValid.lean`) is the five premises.
  `Tx.Admissible` (`Consensus/TxContextual.lean`) extends it with three
  more: the absolute lock time, the no-overwrite condition, and the
  scripts. The lock time belongs to `ContextualCheckBlock` and BIP30 to its
  own block-level rule (`Consensus/Bip30.lean`); the scripts have their
  block rule (`Consensus/BlockScripts.lean`)
  (`Tx.admissible_iff_inputsValid`).

  `BlockInputsValid` folds it over a block: every transaction that is not
  coinbase-shaped satisfies `Tx.InputsValid` against the set after the
  transactions before it, at the block's height, with the coins they created
  stamped as `UtxoSet.applyTxs` stamps them. The checker
  `UtxoSet.checkBlockInputs` threads the set through the transactions.

  The relation to `UtxoSet.applyChecked`: a transaction that passes
  `applyChecked` is well formed, so it is not coinbase-shaped, and its
  provenance stamp is the one `applyTxs` gives it
  (`UtxoSet.applyChecked_eq_some_iff_inputsValid`). Folding `applyChecked`
  over a list of transactions succeeds exactly when each is well formed and
  admissible against the running set, and then ends at `applyTxs`
  (`UtxoSet.foldlM_applyChecked_eq_some_iff`); so it implies the block fold
  (`blockInputsValid_of_foldlM_applyChecked`). The converse needs the three
  premises the block fold leaves out and well-formedness.

  Checked claims:

  * `Tx.admissible_iff_inputsValid`: `Tx.Admissible` is `Tx.InputsValid`
    together with the lock-time, no-overwrite and script premises.
  * `Tx.not_coinbase_of_wellFormed`: a well-formed transaction is not
    coinbase-shaped.
  * `UtxoSet.checkBlockInputs_iff`: the block checker accepts exactly when
    `BlockInputsValid` holds.
  * `UtxoSet.applyChecked_eq_some_iff_inputsValid`: the guarded step
    succeeds exactly when the transaction is well formed, satisfies the five
    premises and the other three, and the result is the action with the
    provenance `applyTxs` stamps.
  * `UtxoSet.foldlM_applyChecked_eq_some_iff`: folding the guarded step
    succeeds exactly when every transaction is well formed and admissible
    against the set after the ones before it, with the result `applyTxs`.
  * `blockInputsValid_of_foldlM_applyChecked`: a successful fold of the
    guarded step gives the block fold.
  * `BlockInputsValid.valueOut_le`: under the block fold, each non-coinbase
    transaction's output value is at most the value of the coin list
    `blockSpentCoins?` computes for it, which is the cover premise of
    `BlockSupplyPremises`.
-/

namespace BtcLean

open Consensus

/-- A transaction is admissible exactly when it satisfies the five
`CheckTxInputs` premises at the context's height, its absolute lock-time
condition holds, it creates no outpoint of the set, and every input passes
the script judgment. -/
theorem Tx.admissible_iff_inputsValid {scriptOk : ScriptCheck} {utxos : UtxoSet}
    {clock : LockTimeClock} {ctx : TxContext} {tx : Tx} :
    Tx.Admissible scriptOk utxos clock ctx tx ↔
      tx.InputsValid utxos ctx.height ∧ tx.body.LockTimeSatisfied clock ctx ∧
        (∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos) ∧
        ∀ i < tx.body.inputs.val.length, scriptOk (tx.spentCoins utxos) i tx = true :=
  ⟨fun h => ⟨h.toInputsValid, h.lock_time_satisfied, h.creates_do_not_overwrite, h.scripts_ok⟩,
    fun ⟨h, hlock, hnew, hscripts⟩ => ⟨h, hlock, hnew, hscripts⟩⟩

/-- A well-formed transaction is not coinbase-shaped: its inputs name no
null outpoint. -/
theorem Tx.not_coinbase_of_wellFormed {tx : Tx} (h : tx.WellFormed) : ¬ tx.Coinbase := by
  intro hcb
  unfold Tx.Coinbase at hcb
  have hnull := h.allInputOutpointsNeNull
  unfold Tx.AllInputOutpointsNeNull TxBody.spends at hnull
  revert hnull hcb
  cases tx.body.inputs.val with
  | nil => simp
  | cons input rest =>
    cases rest with
    | nil => intro hcb hnull; exact hnull input.prevout (by simp) hcb
    | cons _ _ => simp

/-! ## The block fold -/

/-- Every transaction of `txs` that is not coinbase-shaped satisfies the five
`CheckTxInputs` premises at `height` against the set after applying the
transactions before it. -/
def BlockInputsValid (utxos : UtxoSet) (height : Nat) (txs : List Tx) : Prop :=
  ∀ i (hi : i < txs.length), ¬ txs[i].Coinbase →
    txs[i].InputsValid (utxos.applyTxs height (txs.take i)) height

/-- Check `BlockInputsValid` by threading the set through the
transactions. -/
def UtxoSet.checkBlockInputs (utxos : UtxoSet) (height : Nat) : List Tx → Bool
  | [] => true
  | tx :: txs =>
    (decide tx.Coinbase || tx.checkInputs utxos height)
      && (utxos.apply (tx.blockProvenance height) tx.body).checkBlockInputs height txs

/-- The block checker accepts exactly when every transaction that is not
coinbase-shaped satisfies the five premises against the set after the
transactions before it. -/
theorem UtxoSet.checkBlockInputs_iff {height : Nat} :
    ∀ {utxos : UtxoSet} {txs : List Tx},
      utxos.checkBlockInputs height txs = true ↔ BlockInputsValid utxos height txs
  | utxos, [] => by simp [checkBlockInputs, BlockInputsValid]
  | utxos, tx :: txs => by
    rw [checkBlockInputs, Bool.and_eq_true, checkBlockInputs_iff, Bool.or_eq_true,
      decide_eq_true_eq, Tx.checkInputs_iff]
    constructor
    · rintro ⟨hfirst, hrest⟩ i hi hcb
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hcb ⊢
        simpa [applyTxs] using hfirst.resolve_left hcb
      | succ i =>
        simpa [applyTxs_cons] using hrest i (by simpa using hi) (by simpa using hcb)
    · intro h
      refine ⟨?_, fun i hi hcb => ?_⟩
      · by_cases hcb : tx.Coinbase
        · exact Or.inl hcb
        · exact Or.inr (h 0 (by simp) hcb)
      · have := h (i + 1) (by simpa using hi) (by simpa using hcb)
        simpa [applyTxs_cons] using this

/-- Decides `BlockInputsValid` with `UtxoSet.checkBlockInputs`. -/
instance instDecidableBlockInputsValid (utxos : UtxoSet) (height : Nat) (txs : List Tx) :
    Decidable (BlockInputsValid utxos height txs) :=
  decidable_of_iff _ UtxoSet.checkBlockInputs_iff

namespace Consensus

/-- The input rule of a block at `height` over (UTXO set before the block,
block): `BlockInputsValid` for its transactions. -/
def blockInputsRule (height : Nat) : Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input => BlockInputsValid input.1 height input.2.txs.val

/-- The input rule holds exactly when every transaction of the block that is
not coinbase-shaped satisfies the five `CheckTxInputs` premises against the
set after the transactions before it. -/
theorem blockInputsRule_holds_iff (height : Nat) (utxos : UtxoSet) (block : Block) :
    (blockInputsRule height).Holds (utxos, block) ↔
      ∀ i (hi : i < block.txs.val.length), ¬ block.txs.val[i].Coinbase →
        block.txs.val[i].InputsValid (utxos.applyTxs height (block.txs.val.take i)) height :=
  Iff.rfl

end Consensus

/-! ## Relation to the guarded step -/

/-- The guarded step succeeds exactly when the transaction is well formed,
satisfies the five `CheckTxInputs` premises at the context's height, its
lock-time, no-overwrite and script premises hold, and the result is the
action with the provenance `UtxoSet.applyTxs` stamps on it. -/
theorem UtxoSet.applyChecked_eq_some_iff_inputsValid {scriptOk : ScriptCheck}
    {utxos next : UtxoSet} {clock : LockTimeClock} {ctx : TxContext} {tx : Tx} :
    utxos.applyChecked scriptOk clock ctx tx = some next ↔
      tx.WellFormed ∧ tx.InputsValid utxos ctx.height ∧ tx.body.LockTimeSatisfied clock ctx ∧
        (∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos) ∧
        (∀ i < tx.body.inputs.val.length, scriptOk (tx.spentCoins utxos) i tx = true) ∧
        next = utxos.apply (tx.blockProvenance ctx.height) tx.body := by
  rw [applyChecked_eq_some_iff, Tx.admissible_iff_inputsValid]
  constructor
  · rintro ⟨hwf, ⟨hin, hlock, hnew, hscripts⟩, rfl⟩
    refine ⟨hwf, hin, hlock, hnew, hscripts, ?_⟩
    simp [Tx.blockProvenance, Tx.not_coinbase_of_wellFormed hwf]
  · rintro ⟨hwf, hin, hlock, hnew, hscripts, rfl⟩
    refine ⟨hwf, ⟨hin, hlock, hnew, hscripts⟩, ?_⟩
    simp [Tx.blockProvenance, Tx.not_coinbase_of_wellFormed hwf]

/-- Folding the guarded step over a list of transactions succeeds with
`final` exactly when every transaction is well formed and admissible against
the set after applying the transactions before it with `UtxoSet.applyTxs`,
and `final` is the set after applying them all. -/
theorem UtxoSet.foldlM_applyChecked_eq_some_iff {scriptOk : ScriptCheck}
    {clock : LockTimeClock} {ctx : TxContext} :
    ∀ {utxos final : UtxoSet} {txs : List Tx},
      txs.foldlM (fun view tx => view.applyChecked scriptOk clock ctx tx) utxos = some final ↔
        (∀ i (hi : i < txs.length), txs[i].WellFormed ∧
          Tx.Admissible scriptOk (utxos.applyTxs ctx.height (txs.take i)) clock ctx txs[i]) ∧
        final = utxos.applyTxs ctx.height txs
  | utxos, final, [] => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, List.length_nil,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and, applyTxs, List.foldl_nil]
    exact eq_comm
  | utxos, final, tx :: txs => by
    rw [List.foldlM_cons]
    change Option.bind _ _ = _ ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨next, hnext, hrest⟩
      obtain ⟨hwf, hadm, rfl⟩ := applyChecked_eq_some_iff.mp hnext
      have hstamp : (⟨ctx.height, false⟩ : Provenance) = tx.blockProvenance ctx.height := by
        simp [Tx.blockProvenance, Tx.not_coinbase_of_wellFormed hwf]
      rw [hstamp] at hrest
      obtain ⟨hall, rfl⟩ := foldlM_applyChecked_eq_some_iff.mp hrest
      refine ⟨fun i hi => ?_, by rw [applyTxs_cons]⟩
      cases i with
      | zero => simpa [applyTxs] using And.intro hwf hadm
      | succ i => simpa [applyTxs_cons] using hall i (by simpa using hi)
    · rintro ⟨hall, rfl⟩
      have hfirst := hall 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero] at hfirst
      have hstamp : (⟨ctx.height, false⟩ : Provenance) = tx.blockProvenance ctx.height := by
        simp [Tx.blockProvenance, Tx.not_coinbase_of_wellFormed hfirst.1]
      refine ⟨utxos.apply (tx.blockProvenance ctx.height) tx.body,
        applyChecked_eq_some_iff.mpr ⟨hfirst.1, by simpa [applyTxs] using hfirst.2,
          by rw [hstamp]⟩, ?_⟩
      refine foldlM_applyChecked_eq_some_iff.mpr ⟨fun i hi => ?_, by rw [applyTxs_cons]⟩
      exact hall (i + 1) (by simpa using hi)

/-- A successful fold of the guarded step over a list of transactions gives
the block fold of the five `CheckTxInputs` premises at the context's height,
and ends at the set `UtxoSet.applyTxs` gives. -/
theorem blockInputsValid_of_foldlM_applyChecked {scriptOk : ScriptCheck}
    {clock : LockTimeClock} {ctx : TxContext} {utxos final : UtxoSet} {txs : List Tx}
    (h : txs.foldlM (fun view tx => view.applyChecked scriptOk clock ctx tx) utxos = some final) :
    BlockInputsValid utxos ctx.height txs ∧ final = utxos.applyTxs ctx.height txs := by
  obtain ⟨hall, hfinal⟩ := UtxoSet.foldlM_applyChecked_eq_some_iff.mp h
  exact ⟨fun i hi _ => (Tx.admissible_iff_inputsValid.mp (hall i hi).2).1, hfinal⟩

/-- Under the block fold, every transaction that is not coinbase-shaped has
an output value at most the value of the coin list `blockSpentCoins?`
computes for it. -/
theorem BlockInputsValid.valueOut_le {utxos : UtxoSet} {height : Nat} {txs : List Tx}
    {spentCoins : List (List Coin)} (hvalid : BlockInputsValid utxos height txs)
    (hcoins : utxos.blockSpentCoins? height txs = some spentCoins) :
    ∀ coins tx, (coins, tx) ∈ spentCoins.zip txs → ¬ tx.Coinbase →
      tx.valueOut ≤ coinsValue coins := by
  intro coins tx hmem hcb
  obtain ⟨hlen, hall⟩ := UtxoSet.blockSpentCoins?_eq_some_iff.mp hcoins
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hi₁ : i < spentCoins.length := by simp at hi; omega
  have hi₂ : i < txs.length := by simp at hi; omega
  simp only [List.getElem_zip, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  have hlookup := hall i hi₁ hi₂
  unfold Tx.inputCoins? at hlookup
  simp only [hcb, ↓reduceIte] at hlookup
  rw [Tx.spentCoins?_coinsValue hlookup]
  exact (hvalid i hi₂ hcb).values_cover

end BtcLean
