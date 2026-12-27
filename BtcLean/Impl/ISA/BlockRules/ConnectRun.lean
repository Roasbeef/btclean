import BtcLean.Impl.ISA.BlockRules.CoinCache

/-!
  # How btcd's coin cache connects the transactions of a block

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- btcd connects the transactions of a block to the table in order. For each one it spends the
coins of the inputs and then puts the outputs into the table. It stops at the first coin that it
does not find. The table `t` becomes `t'`, and `coins` are the coins that btcd has taken. -/
inductive CoinTable.ConnectRun (base : OutPoint → Option Coin) (height : Nat) :
    CoinTable → List Tx → CoinTable → List Coin → Bool → Prop
  /-- No transaction is left. -/
  | done (t : CoinTable) : ConnectRun base height t [] t [] true
  /-- A coin of the next transaction is missing. -/
  | missing {t t' : CoinTable} {tx : Tx} {txs : List Tx} {coins : List Coin} :
      t.SpendRun base (spentBy tx) t' coins false →
      ConnectRun base height t (tx :: txs) t' coins false
  /-- btcd connects the next transaction and goes on. -/
  | next {t t₁ t' : CoinTable} {tx : Tx} {txs : List Tx} {coins rest : List Coin} {all : Bool} :
      t.SpendRun base (spentBy tx) t₁ coins true →
      ConnectRun base height (t₁.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates) txs t'
        rest all →
      ConnectRun base height t (tx :: txs) t' (coins ++ rest) all

end BtcLean.Impl.ISA.BlockRules
