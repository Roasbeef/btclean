import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # What btcd does to a view for the transactions of a block

  The inputs of a coinbase transaction are not coins. For all other transactions btcd needs an
  entry for each input. It does not look at the flags of the entry, because other functions have
  done so before.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The outpoints of the coins that a transaction spends. -/
def spentBy (tx : Tx) : List OutPoint := if tx.Coinbase then [] else tx.body.spends

/-- The view behind a transaction and the coins that it spends. There is no view if an entry is
missing. -/
def CoinTable.connectTx? (t : CoinTable) (height : Nat) (tx : Tx) :
    Option (CoinTable × List Coin) :=
  if ∀ o ∈ spentBy tx, (t.entry o).isSome then
    some ((t.spendAll (spentBy tx)).putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates,
      t.taken (spentBy tx))
  else none

/-- The view behind these transactions and the coins that they spend. -/
def CoinTable.connectTxs? (t : CoinTable) (height : Nat) :
    List Tx → Option (CoinTable × List Coin)
  | [] => some (t, [])
  | tx :: txs => (t.connectTx? height tx).bind fun x =>
    (x.1.connectTxs? height txs).map fun y => (y.1, x.2 ++ y.2)

end BtcLean.Impl.ISA.BlockRules
