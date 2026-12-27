import BtcLean.Impl.ISA.BlockRules.CoinCache

/-!
  # How btcd's coin cache connects the transactions of a block

  Checked claims:

  * `ConnectRun.done`, `ConnectRun.missing`, `ConnectRun.next`: the three ways in which a
    connection of transactions goes on.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- btcd connects the transactions of a block to the table in order. For each one it spends the
coins of the inputs and then puts the outputs into the table. It stops at the first coin that it
does not find. The table `t` becomes `t'`, and `coins` are the coins that btcd has taken. -/
def CoinTable.ConnectRun (base : OutPoint → Option Coin) (height : Nat) :
    CoinTable → List Tx → CoinTable → List Coin → Bool → Prop
  | t, [], t', coins, all => t' = t ∧ coins = [] ∧ all = true
  | t, tx :: txs, t', coins, all =>
    (t.SpendRun base (spentBy tx) t' coins false ∧ all = false) ∨
      ∃ t₁ first rest, t.SpendRun base (spentBy tx) t₁ first true ∧
        ConnectRun base height (t₁.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates) txs t'
          rest all ∧ coins = first ++ rest

/-- No transaction is left. -/
theorem CoinTable.ConnectRun.done {base : OutPoint → Option Coin} {height : Nat} (t : CoinTable) :
    CoinTable.ConnectRun base height t [] t [] true :=
  ⟨rfl, rfl, rfl⟩

/-- A coin of the next transaction is missing. -/
theorem CoinTable.ConnectRun.missing {base : OutPoint → Option Coin} {height : Nat}
    {t t' : CoinTable} {tx : Tx} {txs : List Tx} {coins : List Coin}
    (spent : t.SpendRun base (spentBy tx) t' coins false) :
    CoinTable.ConnectRun base height t (tx :: txs) t' coins false :=
  .inl ⟨spent, rfl⟩

/-- btcd connects the next transaction and goes on. -/
theorem CoinTable.ConnectRun.next {base : OutPoint → Option Coin} {height : Nat}
    {t t₁ t' : CoinTable} {tx : Tx} {txs : List Tx} {coins rest : List Coin} {all : Bool}
    (spent : t.SpendRun base (spentBy tx) t₁ coins true)
    (after : CoinTable.ConnectRun base height
      (t₁.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates) txs t' rest all) :
    CoinTable.ConnectRun base height t (tx :: txs) t' (coins ++ rest) all :=
  .inr ⟨t₁, coins, rest, spent, after, rfl⟩

end BtcLean.Impl.ISA.BlockRules
