import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # Loading coins into a view of btcd

  btcd asks the coin cache for the coins of some outpoints and stores a copy of each entry in
  the view. The copy is nil if the cache has no entry.

  Checked claims:
  * `CoinTable.shown_load`: the view shows the same coins as before, if the coins below the
    view are those of the cache and the view had no entries for these outpoints.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The coin that an entry stands for. -/
def coinOf (e : Option CoinEntry) : Option Coin :=
  e.bind fun e => if e.spent then none else some e.coin

/-- The entries of a list are in the view. -/
def CoinTable.load (t : CoinTable) (l : List (OutPoint × Option CoinEntry)) : CoinTable :=
  l.foldl (fun t x => Function.update t x.1 (some x.2)) t

variable {t : CoinTable} {base : OutPoint → Option Coin} {o : OutPoint}
  {l : List (OutPoint × Option CoinEntry)}

/-- An entry decides alone. -/
theorem CoinTable.shown_some {e : Option CoinEntry} (at_ : t o = some e) :
    t.shown base o = coinOf e := by
  unfold shown coinOf
  rw [at_]
  cases e <;> rfl

/-- The outpoints of the list have entries now. The other entries have not changed. -/
theorem CoinTable.load_mem (o : OutPoint) :
    (o ∉ l.map Prod.fst ∧ t.load l o = t o) ∨ ∃ e, (o, e) ∈ l ∧ t.load l o = some e := by
  induction l generalizing t with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons x l ih =>
    rcases ih (t := Function.update t x.1 (some x.2)) with ⟨no, same⟩ | ⟨e, mem, same⟩
    · by_cases eq : o = x.1
      · subst eq
        exact .inr ⟨x.2, .head _, same.trans (Function.update_self ..)⟩
      · exact .inl ⟨by simp_all, same.trans (Function.update_of_ne eq _ _)⟩
    · exact .inr ⟨e, .tail _ mem, same⟩

/-- Loading does not change what the view shows if there were no entries for the outpoints. -/
theorem CoinTable.shown_load (right : ∀ x ∈ l, coinOf x.2 = base x.1)
    (new : ∀ x ∈ l, t x.1 = none) : (t.load l).shown base = t.shown base := by
  funext o
  rcases load_mem (t := t) (l := l) o with ⟨_, same⟩ | ⟨e, mem, same⟩
  · unfold shown
    rw [same]
  · rw [shown_some same, right _ mem, shown, new _ mem]

end BtcLean.Impl.ISA.BlockRules
