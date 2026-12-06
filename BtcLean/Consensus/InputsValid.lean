import BtcLean.Chainstate.Apply
import BtcLean.Consensus.Limits
/-!
  # The `CheckTxInputs` premises of a transaction

  Bitcoin Core v28.0's `Consensus::CheckTxInputs`
  (`src/consensus/tx_verify.cpp:164-205`) checks five things of a
  transaction that is not a coinbase, against a coins view at a height:

  * `bad-txns-inputs-missingorspent`: every input's outpoint is in the view;
  * `bad-txns-premature-spend-of-coinbase`: every spent coinbase coin is at
    least `COINBASE_MATURITY` blocks deep;
  * `bad-txns-inputvalues-outofrange`: the input values stay in
    `MoneyRange`;
  * `bad-txns-in-belowout`: the inputs cover the outputs;
  * `bad-txns-fee-outofrange`: the fee stays in `MoneyRange`.

  `Tx.InputsValid` states the five, and `Tx.checkInputs` decides them. They
  are defined once, here: the block rule `BlockConnects` reads them through
  `BlockInputsValidCore` (`Consensus/BlockCoreView.lean`), and the
  transaction premise `Tx.Admissible` (`Consensus/TxContextual.lean`)
  extends `Tx.InputsValid` with its remaining fields.

  Core's `MoneyRange` checks on value-in and fee are kept even though `Nat`
  eliminates arithmetic overflow: the premises range over an arbitrary
  `UtxoSet`, not only states reachable from genesis
  (`src/consensus/tx_verify.cpp:184-200`). On the running views of a valid
  mainnet chain they are implied by the other premises and distinct inputs
  (`ValidChain.inputsValid_iff_mainnet`, `Consensus/InputMoneyRange.lean`).

  Checked claims:

  * `Coin.isMature_iff`: the maturity checker accepts a coin at a height
    exactly when the coin is non-coinbase or `coinbaseMaturity` blocks deep.
  * `Tx.checkInputs_iff`: the checker accepts exactly when the five
    premises hold.
-/

namespace BtcLean

/-- Decide that a coin is spendable at `height`: immediately, unless it was
created in coinbase position, and then only once `coinbaseMaturity` blocks
deep ([Bitcoin Core v28.0, `tx_verify.cpp` lines
178–181](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L178-L181)). -/
def Coin.isMature (coin : Coin) (height : Nat) : Bool :=
  !coin.provenance.coinbase
    || decide (coin.provenance.height + Consensus.coinbaseMaturity ≤ height)

/-- The specification `Coin.isMature` enforces: coinbase provenance implies
the creation height is at least `coinbaseMaturity` blocks above. -/
def Coin.Mature (coin : Coin) (height : Nat) : Prop :=
  coin.provenance.coinbase = true →
    coin.provenance.height + Consensus.coinbaseMaturity ≤ height

/-- The maturity checker accepts a coin at a height exactly when the coin is
`Mature` there. -/
theorem Coin.isMature_iff {coin : Coin} {height : Nat} :
    coin.isMature height = true ↔ coin.Mature height := by
  simp only [isMature, Mature, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro (hcb | hdeep) htrue
    · rw [htrue] at hcb
      cases hcb
    · exact hdeep
  · intro h
    cases hcb : coin.provenance.coinbase with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h hcb)

/-- The five `CheckTxInputs` premises for a transaction against a set at a
height ([Bitcoin Core v28.0, `tx_verify.cpp` lines
164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204)). -/
structure Tx.InputsValid (utxos : UtxoSet) (height : Nat) (tx : Tx) : Prop where
  /-- Every input's outpoint is an unspent coin
  (`bad-txns-inputs-missingorspent`; [Bitcoin Core v28.0, `tx_verify.cpp` lines
  164–170](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L170)). -/
  spends_mem : ∀ o ∈ tx.body.spends, o ∈ utxos
  /-- Every coinbase coin spent is at least `coinbaseMaturity` blocks deep
  (`bad-txns-premature-spend-of-coinbase`; [Bitcoin Core v28.0,
  `tx_verify.cpp` lines 178–181](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L178-L181)). -/
  spends_mature : ∀ o ∈ tx.body.spends, ∀ coin, utxos.lookup o = some coin → coin.Mature height
  /-- The total input value stays within `maxMoney`; in `Nat` this one total
  bound subsumes Core's per-coin and running-total `MoneyRange` checks
  (`bad-txns-inputvalues-outofrange`; [Bitcoin Core v28.0, `tx_verify.cpp`
  lines 184–188](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L184-L188)). -/
  input_values_bounded : (tx.body.spends.map utxos.valueAt).sum ≤ Consensus.maxMoney
  /-- The inputs cover the outputs: value out at most value in, in `Nat`;
  fee non-negativity is this same fact (`bad-txns-in-belowout`; [Bitcoin
  Core v28.0, `tx_verify.cpp` lines
  191–195](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L191-L195)). -/
  values_cover : (tx.body.outputs.val.map fun o => o.value.toNat).sum
    ≤ (tx.body.spends.map utxos.valueAt).sum
  /-- The fee, input value minus output value in `Nat`, stays within
  `maxMoney` (`bad-txns-fee-outofrange`; [Bitcoin Core v28.0, `tx_verify.cpp`
  lines 197–200](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L197-L200)). -/
  fee_bounded : (tx.body.spends.map utxos.valueAt).sum
      - (tx.body.outputs.val.map fun o => o.value.toNat).sum
    ≤ Consensus.maxMoney

/-- Decide the five `CheckTxInputs` premises. -/
def Tx.checkInputs (utxos : UtxoSet) (height : Nat) (tx : Tx) : Bool :=
  tx.body.spends.all (fun o => (utxos.lookup o).isSome)
    && tx.body.spends.all (fun o => ((utxos.lookup o).map (·.isMature height)).getD true)
    && decide ((tx.body.spends.map utxos.valueAt).sum ≤ Consensus.maxMoney)
    && decide ((tx.body.outputs.val.map fun o => o.value.toNat).sum
        ≤ (tx.body.spends.map utxos.valueAt).sum)
    && decide ((tx.body.spends.map utxos.valueAt).sum
        - (tx.body.outputs.val.map fun o => o.value.toNat).sum ≤ Consensus.maxMoney)

/-- The checker accepts a transaction exactly when it satisfies the five
`CheckTxInputs` premises. -/
theorem Tx.checkInputs_iff {utxos : UtxoSet} {height : Nat} {tx : Tx} :
    tx.checkInputs utxos height = true ↔ tx.InputsValid utxos height := by
  simp only [checkInputs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hmem, hmature⟩, hbound⟩, hcover⟩, hfee⟩
    refine ⟨fun o ho => Finmap.lookup_isSome.mp (hmem o ho), ?_, hbound, hcover, hfee⟩
    intro o ho coin hcoin
    have hgetD := hmature o ho
    rw [hcoin] at hgetD
    exact Coin.isMature_iff.mp hgetD
  · rintro ⟨hmem, hmature, hbound, hcover, hfee⟩
    refine ⟨⟨⟨⟨fun o ho => Finmap.lookup_isSome.mpr (hmem o ho), ?_⟩, hbound⟩, hcover⟩, hfee⟩
    intro o ho
    cases hcoin : utxos.lookup o with
    | none => rfl
    | some coin => exact Coin.isMature_iff.mpr (hmature o ho coin hcoin)

/-- Decides `Tx.InputsValid` with `Tx.checkInputs`. -/
instance instDecidableInputsValid (utxos : UtxoSet) (height : Nat) :
    DecidablePred (Tx.InputsValid utxos height) :=
  fun _ => decidable_of_iff _ Tx.checkInputs_iff

end BtcLean
