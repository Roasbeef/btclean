import BtcLean.Impl.ISA.BlockRules.CoinBlock

/-!
  # What btcd's coin cache does with one input

  The cache of btcd lies above a database. A table of the cache has an entry for each outpoint
  that the cache has looked for. btcd reads an entry from the database if the cache has none,
  and it removes a spent entry at once if there is none below.

  Checked claims:

  * `SpendRun.done`, `SpendRun.missing`, `SpendRun.next`: the three ways in which a run of
    spends goes on.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The entry for a coin that btcd has read from the database. -/
def CoinEntry.loaded (c : Coin) : CoinEntry := ⟨c, false, false, false⟩

/-- The table `t'` is the table `t` after btcd has looked for the outpoint `o`. The database has
the coins `base`. btcd may keep a nil entry for an outpoint that the database does not have. -/
def CoinTable.Fetched (base : OutPoint → Option Coin) (t : CoinTable) (o : OutPoint)
    (t' : CoinTable) : Prop :=
  (t o ≠ none ∧ t' = t) ∨
    t o = none ∧
      (t' = Function.update t o (some ((base o).map CoinEntry.loaded)) ∨ base o = none ∧ t' = t)

/-- btcd spends the entry of `o`. It removes a fresh entry, because there is none below. -/
def CoinTable.consume (t : CoinTable) (o : OutPoint) : CoinTable :=
  match t.entry o with
  | some e => if e.fresh then Function.update t o none else t.spend o
  | none => t

/-- btcd spends a list of outpoints in order, and stops at the first one whose coin it does not
find. The table `t` becomes `t'`, and `coins` are the coins that btcd has taken. The last
argument says whether it found all coins. The database has the coins `base`. -/
def CoinTable.SpendRun (base : OutPoint → Option Coin) :
    CoinTable → List OutPoint → CoinTable → List Coin → Bool → Prop
  | t, [], t', coins, all => t' = t ∧ coins = [] ∧ all = true
  | t, o :: os, t', coins, all =>
    (t.Fetched base o t' ∧ t'.entry o = none ∧ coins = [] ∧ all = false) ∨
      ∃ t₁ e rest, t.Fetched base o t₁ ∧ t₁.entry o = some e ∧
        SpendRun base (t₁.consume o) os t' rest all ∧ coins = e.coin :: rest

/-- No outpoint is left. -/
theorem CoinTable.SpendRun.done {base : OutPoint → Option Coin} (t : CoinTable) :
    CoinTable.SpendRun base t [] t [] true :=
  ⟨rfl, rfl, rfl⟩

/-- The coin of the next outpoint is missing. -/
theorem CoinTable.SpendRun.missing {base : OutPoint → Option Coin} {t t' : CoinTable}
    {o : OutPoint} {os : List OutPoint} (fetched : t.Fetched base o t') (no : t'.entry o = none) :
    CoinTable.SpendRun base t (o :: os) t' [] false :=
  .inl ⟨fetched, no, rfl, rfl⟩

/-- btcd consumes the entry of the next outpoint and goes on. -/
theorem CoinTable.SpendRun.next {base : OutPoint → Option Coin} {t t₁ t' : CoinTable}
    {o : OutPoint} {os : List OutPoint} {e : CoinEntry} {coins : List Coin} {all : Bool}
    (fetched : t.Fetched base o t₁) (found : t₁.entry o = some e)
    (rest : CoinTable.SpendRun base (t₁.consume o) os t' coins all) :
    CoinTable.SpendRun base t (o :: os) t' (e.coin :: coins) all :=
  .inr ⟨t₁, e, coins, fetched, found, rest, rfl⟩

end BtcLean.Impl.ISA.BlockRules
