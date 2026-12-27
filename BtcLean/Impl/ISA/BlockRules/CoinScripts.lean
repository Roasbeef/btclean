import BtcLean.Consensus.BlockScripts
import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Script.Spend.ScriptCheck

/-!
  # The scripts of a block over btcd's view

  btcd checks all scripts of a block at once, behind the changes of the view. A spent entry still
  has the coin.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus

/-- Each input of the transactions passes with the coins in the view, spent or not. A coinbase
transaction has no scripts to check. -/
def CoinTable.ScriptsPass (t : CoinTable) (flags : Script.Flags) (txs : List Tx) : Prop :=
  ∀ tx ∈ txs, ¬tx.Coinbase →
    InputScriptsPass (Script.scriptCheck flags) (t.taken tx.body.spends) tx

end BtcLean.Impl.ISA.BlockRules
