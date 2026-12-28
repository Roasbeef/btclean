import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # The coins that btcd loads for a block

  In front of the checks of a block, btcd collects the outpoints of its inputs that are not in
  the view yet. It skips the outputs of earlier transactions of the block, because the checks add
  them to the view later.

  Checked claims:
  * `places_find`: the position that btcd finds for an id belongs to a transaction with this id.
  * `CoinTable.need_length`: the list has at most one more outpoint for each input.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The positions of the transactions by their ids. The last one counts if two ids are equal. -/
def placeAll (l : List (Tx × Nat)) (f : Hash256 → Option Nat) : Hash256 → Option Nat :=
  l.foldl (fun f x => Function.update f x.1.txid (some x.2)) f

/-- The positions of the transactions of a block. -/
def places (txs : List Tx) : Hash256 → Option Nat := placeAll txs.zipIdx fun _ => none

/-- The transaction that btcd takes the output from, for an input of the transaction with the
number `i + 1`. -/
def origin (txs : List Tx) (i : Nat) (o : OutPoint) : Option Tx :=
  (places txs o.txid).bind fun j => if j ≤ i then txs[j]? else none

/-- btcd looks at one outpoint. The list has the outpoints to load. It skips an outpoint of an
earlier transaction of the block, and one for which the view has an entry. -/
def CoinTable.need (t : CoinTable) (txs : List Tx) (i : Nat) (l : List OutPoint) (o : OutPoint) :
    List OutPoint :=
  if (origin txs i o).isSome ∨ (t o).isSome then l else l ++ [o]

/-- btcd looks at the inputs of the transactions of the list. Each comes with its number. -/
def CoinTable.needs (t : CoinTable) (txs : List Tx) (x : List (Tx × Nat)) (l : List OutPoint) :
    List OutPoint :=
  x.foldl (fun l y => y.1.body.spends.foldl (t.need txs y.2) l) l

/-- The outpoints to load for a block. The coinbase transaction has no coins to load. -/
def CoinTable.needAll (t : CoinTable) (txs : List Tx) : List OutPoint :=
  t.needs txs txs.tail.zipIdx []

/-- The outpoints of a list for which the view has no entry. -/
def CoinTable.missing (t : CoinTable) (os : List OutPoint) : List OutPoint :=
  os.filter fun o => (t o).isNone

/-- One more outpoint. -/
theorem CoinTable.missing_take (t : CoinTable) {os : List OutPoint} {i : Nat}
    (lt : i < os.length) : t.missing (os.take (i + 1)) =
      if (t os[i]).isSome then t.missing (os.take i) else t.missing (os.take i) ++ [os[i]] := by
  rw [missing, List.take_succ_eq_append_getElem lt, List.filter_append]
  cases one : t os[i] <;> simp [one, missing]

/-- There are at most as many outpoints. -/
theorem CoinTable.missing_length (t : CoinTable) (os : List OutPoint) (i : Nat) :
    (t.missing (os.take i)).length ≤ i :=
  (List.length_filter_le ..).trans (List.length_take_le ..)

/-- The position belongs to a transaction with this id. -/
theorem placeAll_find {l : List (Tx × Nat)} {f : Hash256 → Option Nat} {h : Hash256} {j : Nat}
    (at_ : placeAll l f h = some j) : f h = some j ∨ ∃ tx, (tx, j) ∈ l ∧ tx.txid = h := by
  induction l generalizing f with
  | nil => exact .inl at_
  | cons x l ih =>
    rcases ih at_ with old | ⟨tx, mem, eq⟩
    · change Function.update f x.1.txid (some x.2) h = some j at old
      by_cases eq : h = x.1.txid
      · subst eq
        rw [Function.update_self] at old
        cases old
        exact .inr ⟨x.1, .head _, rfl⟩
      · rw [Function.update_of_ne eq] at old
        exact .inl old
    · exact .inr ⟨tx, .tail _ mem, eq⟩

/-- btcd finds only transactions of the block. -/
theorem places_find {txs : List Tx} {h : Hash256} {j : Nat} (at_ : places txs h = some j) :
    ∃ tx, txs[j]? = some tx ∧ tx.txid = h := by
  rcases placeAll_find at_ with none | ⟨tx, mem, eq⟩
  · exact nomatch none
  · exact ⟨tx, List.mem_zipIdx_iff_getElem?.mp mem, eq⟩

/-- The list gets at most one more outpoint. -/
theorem CoinTable.need_length (t : CoinTable) (txs : List Tx) (i : Nat) (l : List OutPoint)
    (o : OutPoint) : (t.need txs i l o).length ≤ l.length + 1 := by
  unfold need
  split
  · exact Nat.le_succ _
  · simp

end BtcLean.Impl.ISA.BlockRules
