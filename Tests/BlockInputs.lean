import BtcLean.Consensus.BlockInputs
import Tests.BlockReward

/-!
  # The input checks of a block

  `#guard`s for `Consensus/BlockInputs.lean` on hand-built blocks with block
  170's header and the `OP_TRUE` spends of `Tests/BlockScripts.lean`. Every
  block has a coinbase first; the rule skips it.

  Cases, one accepting and one rejecting block for each reject string:
  * `bad-txns-inputs-missingorspent`: the parent-then-child block passes
    from the set holding the funding coin; with the two spends swapped, or
    from the empty set, it fails;
  * `bad-txns-premature-spend-of-coinbase`: spending a coinbase coin created
    at height 100 fails at height 199 and passes at height 200;
  * `bad-txns-inputvalues-outofrange`: spending a coin of `maxMoney + 1`
    fails, a coin of `maxMoney` passes;
  * `bad-txns-in-belowout`: paying 50,001 satoshis from a 50,000-satoshi
    coin fails, paying 50,000 passes;
  * `bad-txns-fee-outofrange`: in `Nat` the fee is at most the input value,
    so once the input value is within `maxMoney` so is the fee; the only
    transactions failing the fee check fail the input value check too;
  * a block of only a coinbase passes;
  * folding `applyChecked` (with a script judgment that accepts everything)
    over the parent and the child succeeds and ends at the set `applyTxs`
    gives, and the block fold holds on the same transactions.
-/

namespace Tests.BlockInputs

open BtcLean BtcLean.Consensus Tests.BlockScripts Tests.BlockReward Tests.ScriptSpend

set_option linter.hashCommand false

/-- The input rule's verdict on a block of a zero-value coinbase followed by
`txs`, at `height`, from `utxos`. -/
def inputsVerdict (utxos : UtxoSet) (height : Nat) (txs : List Tx) : Option Bool := do
  let block ← block170
  let coinbase ← coinbasePaying 0
  let candidate ← withTxs block (coinbase :: txs)
  pure ((blockInputsRule height).check (utxos, candidate))

/-- The parent (50,000 to 40,000 satoshis) and the child (40,000 to 30,000
satoshis) of `Tests/BlockScripts.lean`. -/
def parentChild : Option (Tx × Tx) := do
  let (_, _, parent, child) ← inBlockParts
  pure (parent, child)

-- `bad-txns-inputs-missingorspent`.
#guard (parentChild.bind fun (parent, child) => inputsVerdict fundingUtxos 170 [parent, child])
  == some true
#guard (parentChild.bind fun (parent, child) => inputsVerdict fundingUtxos 170 [child, parent])
  == some false
#guard (parentChild.bind fun (parent, child) => inputsVerdict ∅ 170 [parent, child])
  == some false

/-- The set holding one `OP_TRUE` coin of `value` satoshis at
`fundingOutPoint` with provenance `provenance`. -/
def oneCoin (value : Nat) (provenance : Provenance) : UtxoSet :=
  (∅ : UtxoSet).insert fundingOutPoint ⟨⟨UInt64.ofNat value, ⟨opTrue, by decide⟩⟩, provenance⟩

-- `bad-txns-premature-spend-of-coinbase`: a coinbase coin from height 100
-- is spendable from height 200.
#guard ((opTrueSpend fundingOutPoint 40000).bind fun spend =>
  inputsVerdict (oneCoin 50000 ⟨100, true⟩) 199 [spend]) == some false
#guard ((opTrueSpend fundingOutPoint 40000).bind fun spend =>
  inputsVerdict (oneCoin 50000 ⟨100, true⟩) 200 [spend]) == some true
#guard ((opTrueSpend fundingOutPoint 40000).bind fun spend =>
  inputsVerdict (oneCoin 50000 ⟨100, false⟩) 101 [spend]) == some true

-- `bad-txns-inputvalues-outofrange`.
#guard ((opTrueSpend fundingOutPoint 0).bind fun spend =>
  inputsVerdict (oneCoin (maxMoney + 1) ⟨1, false⟩) 170 [spend]) == some false
#guard ((opTrueSpend fundingOutPoint 0).bind fun spend =>
  inputsVerdict (oneCoin maxMoney ⟨1, false⟩) 170 [spend]) == some true

-- `bad-txns-in-belowout`.
#guard ((opTrueSpend fundingOutPoint 50001).bind fun spend =>
  inputsVerdict (oneCoin 50000 ⟨1, false⟩) 170 [spend]) == some false
#guard ((opTrueSpend fundingOutPoint 50000).bind fun spend =>
  inputsVerdict (oneCoin 50000 ⟨1, false⟩) 170 [spend]) == some true

-- A block of only a coinbase passes from any set.
#guard inputsVerdict ∅ 170 [] == some true

/-! ## Relation to the guarded step -/

/-- A context at height 170 with zero times; the spends have lock time 0. -/
def context : TxContext := ⟨170, 0, 0⟩

/-- A script judgment that accepts every input. -/
def acceptAll : ScriptCheck := fun _ _ _ => true

/-- Fold the guarded step, at `context` with `acceptAll`, over `txs`. -/
def foldChecked (utxos : UtxoSet) (txs : List Tx) : Option UtxoSet :=
  txs.foldlM (fun (view : UtxoSet) tx => view.applyChecked acceptAll .blockTime context tx) utxos

-- Folding `applyChecked` over the parent and the child succeeds and ends at
-- the set `applyTxs` gives; the block fold holds; in the other order the
-- fold fails.
#guard (parentChild.map fun (parent, child) =>
  (foldChecked fundingUtxos [parent, child] == some (fundingUtxos.applyTxs 170 [parent, child]),
    fundingUtxos.checkBlockInputs 170 [parent, child],
    (foldChecked fundingUtxos [child, parent]).isNone))
  == some (true, true, true)

end Tests.BlockInputs
