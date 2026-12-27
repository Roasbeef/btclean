import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # What btcd's coin cache does with one input

  The cache of btcd lies above a database. A table of the cache has an entry for each outpoint
  that the cache has looked for. btcd reads an entry from the database if the cache has none,
  and it removes a spent entry at once if there is none below.

  Checked claims: none, this file has only definitions.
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

end BtcLean.Impl.ISA.BlockRules
