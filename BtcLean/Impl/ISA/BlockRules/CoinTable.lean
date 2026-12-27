import BtcLean.Impl.ISA.BlockRules.BtcdUnspendable
import Mathlib.Logic.Function.Basic

/-!
  # The view of btcd as a table

  A UtxoViewpoint of btcd has a map from outpoints to entries. An entry can be nil, and a
  spent coin keeps its entry. If the map has no entry for an outpoint, then the coin cache
  below the view decides.

  Checked claims:
  * `CoinTable.shows_put`: an output that btcd adds to the view, or leaves out, is added to
    the coins.
  * `CoinTable.shows_spend`: a spent entry is a coin less.
  * `CoinTable.shows_connect`: if the view stands for a coin set of Core, then it still does
    so behind a transaction.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- An entry of a view or of the coin cache. -/
structure CoinEntry where
  /-- The coin. -/
  coin : Coin
  /-- The coin is spent. -/
  spent : Bool
  /-- The entry differs from the one below. -/
  modified : Bool
  /-- There is no entry below. -/
  fresh : Bool
deriving DecidableEq

/-- The entries for some outpoints. An entry can be nil. -/
abbrev CoinTable := OutPoint → Option (Option CoinEntry)

/-- The entry that btcd reads. An outpoint without an entry gives nil too. -/
def CoinTable.entry (t : CoinTable) (o : OutPoint) : Option CoinEntry := (t o).join

/-- btcd marks an entry as spent. -/
def CoinEntry.spend (e : CoinEntry) : CoinEntry :=
  if e.spent then e else { e with spent := true, modified := true }

/-- An output becomes a coin of the view, or btcd leaves it out. -/
def CoinTable.put (t : CoinTable) (o : OutPoint) (c : Coin) : CoinTable :=
  if leftOut c.output.scriptPubKey.code.val then t
  else Function.update t o (some (some ⟨c, false, true, true⟩))

/-- The outputs of a list become coins. -/
def CoinTable.putAll (t : CoinTable) (provenance : Provenance) (l : List (OutPoint × TxOut)) :
    CoinTable :=
  l.foldl (fun t x => t.put x.1 ⟨x.2, provenance⟩) t

/-- The entry of an outpoint is spent. -/
def CoinTable.spend (t : CoinTable) (o : OutPoint) : CoinTable :=
  Function.update t o (some ((t.entry o).map CoinEntry.spend))

/-- The entries of a list are spent. -/
def CoinTable.spendAll (t : CoinTable) (l : List OutPoint) : CoinTable := l.foldl .spend t

/-- The coins that btcd reads for these outpoints, also if they are spent. -/
def CoinTable.taken (t : CoinTable) (l : List OutPoint) : List Coin :=
  l.filterMap fun o => (t.entry o).map CoinEntry.coin

/-- What a transaction does to a view. -/
def CoinTable.connect (t : CoinTable) (provenance : Provenance) (body : TxBody) : CoinTable :=
  ((t.spendAll body.spends).putAll provenance body.creates)

/-- The coin that the view shows. The coins `base` are those below the view. -/
def CoinTable.shown (t : CoinTable) (base : OutPoint → Option Coin) (o : OutPoint) :
    Option Coin :=
  match t o with
  | none => base o
  | some none => none
  | some (some e) => if e.spent then none else some e.coin

/-- Core's coin at an outpoint, if its script parses. -/
def parsedCoin (u : UtxoSet) (o : OutPoint) : Option Coin :=
  (u.lookup o).filter fun c => decide (Spend.Parses c.output.scriptPubKey.code.val)

/-- The view stands for Core's coins `u`. -/
def CoinTable.Shows (t : CoinTable) (base : OutPoint → Option Coin) (u : UtxoSet) : Prop :=
  ∀ o, t.shown base o = parsedCoin u o

variable {t : CoinTable} {base : OutPoint → Option Coin} {u : UtxoSet} {o : OutPoint} {c : Coin}
  {l : List OutPoint} {provenance : Provenance} {body : TxBody}

/-- A spent entry is a coin less. -/
theorem CoinTable.shows_spend (h : t.Shows base u) (have_ : (t.entry o).isSome) :
    (t.spend o).Shows base (u.erase o) := fun x => by
  by_cases eq : x = o
  · subst eq
    obtain ⟨e, at_⟩ := Option.isSome_iff_exists.mp have_
    have gone : e.spend.spent = true := by unfold CoinEntry.spend; split <;> simp_all
    simp only [shown, spend, Function.update_self, at_, Option.map_some, gone, ↓reduceIte,
      parsedCoin, Finmap.lookup_erase, Option.filter_none]
  · simp only [shown, spend, Function.update_of_ne eq, parsedCoin, Finmap.lookup_erase_ne eq]
    exact h x

/-- Spending keeps the entries. -/
theorem CoinTable.entry_spend (x : OutPoint) :
    ((t.spend o).entry x).isSome = (t.entry x).isSome := by
  by_cases eq : x = o
  · subst eq
    simp [spend, entry]
  · simp [spend, entry, Function.update_of_ne eq]

/-- The entry of the outpoint is the spent one. -/
theorem CoinTable.spend_entry {e : CoinEntry} (at_ : t.entry o = some e) :
    t.spend o = Function.update t o (some (some e.spend)) := by rw [spend, at_, Option.map_some]

/-- Spending keeps the coins of the entries. -/
theorem CoinTable.taken_spend : (t.spend o).taken l = t.taken l := by
  refine List.filterMap_congr fun x _ => ?_
  by_cases eq : x = o
  · subst eq
    have same (e : CoinEntry) : e.spend.coin = e.coin := by unfold CoinEntry.spend; split <;> rfl
    simp only [spend, entry, Function.update_self, Option.join_some, Option.map_map]
    exact congrArg (Option.map · _) (funext same)
  · simp [spend, entry, Function.update_of_ne eq]

/-- All spent entries are coins less. -/
theorem CoinTable.shows_spendAll (h : t.Shows base u) (have_ : ∀ o ∈ l, (t.entry o).isSome) :
    (t.spendAll l).Shows base (u.spend l) := by
  induction l generalizing t u with
  | nil => exact h
  | cons o l ih =>
    exact ih (shows_spend h (have_ o (.head _))) fun x mem => by
      rw [entry_spend]
      exact have_ x (.tail _ mem)

/-- An output is added to the coins, or both sides leave it out. A coin with the same outpoint
that is still there must have a script that does not parse either. -/
theorem CoinTable.shows_put (h : t.Shows base u)
    (agree : ∀ c', u.lookup o = some c' → ¬Spend.Parses c.output.scriptPubKey.code.val →
      ¬Spend.Parses c'.output.scriptPubKey.code.val) :
    (t.put o c).Shows base (if c.isSpendable then u.insert o c else u) := fun x => by
  unfold put
  by_cases eq : x = o
  · subst eq
    split
    · next out =>
      rw [h x]
      rcases (leftOut_iff _).mp out with no | no
      · rw [ite_eq_right (by simp [Coin.isSpendable, no])]
      · split
        · unfold parsedCoin
          rw [Finmap.lookup_insert]
          cases at_ : u.lookup x with
          | none => simp [Option.filter, no]
          | some c' => simp [Option.filter, no, agree c' at_ no]
        · rfl
    · next out =>
      rw [leftOut_iff, not_or, not_not, Bool.not_eq_true] at out
      rw [ite_eq_left (by simp [Coin.isSpendable, out.1])]
      simp [shown, parsedCoin, out.2, Option.filter]
  · have same : (if leftOut c.output.scriptPubKey.code.val then t
        else Function.update t o (some (some ⟨c, false, true, true⟩))) x = t x := by
      split
      · rfl
      · exact Function.update_of_ne eq _ _
    have same' : (if c.isSpendable then u.insert o c else u).lookup x = u.lookup x := by
      split
      · exact Finmap.lookup_insert_of_ne _ eq
      · rfl
    unfold shown parsedCoin
    rw [same, same']
    exact h x

/-- The outputs of a list are added to the coins. -/
theorem CoinTable.shows_putAll {l : List (OutPoint × TxOut)} (h : t.Shows base u)
    (nodup : (l.map Prod.fst).Nodup)
    (agree : ∀ x ∈ l, ∀ c', u.lookup x.1 = some c' →
      ¬Spend.Parses x.2.scriptPubKey.code.val → ¬Spend.Parses c'.output.scriptPubKey.code.val) :
    (t.putAll provenance l).Shows base
      (u.create ((l.map fun x => (x.1, (⟨x.2, provenance⟩ : Coin))).filter
        fun x => x.2.isSpendable)) := by
  induction l generalizing t u with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    have one := shows_put (c := ⟨x.2, provenance⟩) h (agree x (.head _))
    refine cast (congrArg _ ?_) (ih one nodup fun y mem c' at_ => agree y (.tail _ mem) c' ?_)
    · rw [List.map_cons, List.filter_cons]
      split <;> simp_all [UtxoSet.create]
    · rw [← at_]
      have ne : y.1 ≠ x.1 := fun eq => fresh (eq ▸ List.mem_map_of_mem mem)
      split
      · exact (Finmap.lookup_insert_of_ne _ ne).symm
      · rfl

/-- A transaction does to the view what it does to Core's coins. All coins that it spends must
have an entry. If a coin with one of its outpoints is still there, then both outputs parse or
neither. -/
theorem CoinTable.shows_connect (h : t.Shows base u)
    (have_ : ∀ o ∈ body.spends, (t.entry o).isSome) (few : body.outputs.val.length ≤ 2 ^ 32)
    (agree : ∀ x ∈ body.creates, ∀ c', u.lookup x.1 = some c' →
      ¬Spend.Parses x.2.scriptPubKey.code.val → ¬Spend.Parses c'.output.scriptPubKey.code.val) :
    (t.connect provenance body).Shows base (u.applyCore provenance body) := by
  refine shows_putAll (shows_spendAll h have_) (body.creates_keys_nodup few) fun x mem c' at_ => ?_
  refine agree x mem c' ?_
  by_cases one : x.1 ∈ body.spends
  · rw [UtxoSet.lookup_spend_of_mem one] at at_
    cases at_
  · rwa [UtxoSet.lookup_spend_of_notMem one] at at_

end BtcLean.Impl.ISA.BlockRules
