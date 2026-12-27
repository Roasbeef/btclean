import BtcLean.Consensus.ConnectContext

/-!
# One step of the loop of `ConnectBlock`

`TxConnects` is the conjunction of the checks that Core's loop makes for one transaction, with the
coins and the two totals that the transactions before it have left.

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Consensus

open Script

/-- One step of the loop of `ConnectBlock`: the transaction `tx` spends `coins` of the set `utxos`,
and the totals before it are `fees` and `cost`. -/
structure TxConnects (C : ConnectContext) (utxos : UtxoSet) (fees cost : Nat) (tx : Tx)
    (coins : List Coin) : Prop where
  /-- The coins of the inputs. -/
  found : tx.inputCoins? utxos = some coins
  /-- `CheckTxInputs`. -/
  inputs : ¬tx.Coinbase → tx.InputsValid utxos C.height
  /-- The fees so far are in range. -/
  fees : fees + loopFee coins tx ≤ maxMoney
  /-- The relative locks. -/
  locks : ¬tx.Coinbase → sequenceLocks C.enforce tx.body (coins.map (·.provenance.height)) C.height
    C.previous = true
  /-- The signature operations so far are within the limit. -/
  cost : cost + coreSigOpCost C.flags coins tx ≤ maxBlockSigOpsCost
  /-- The scripts. -/
  scripts : ¬tx.Coinbase → InputScriptsPass (scriptCheck C.flags) coins tx

end BtcLean.Consensus
