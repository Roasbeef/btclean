import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Impl.ISA.BlockRules.CoinTable

/-!
  # The coins that btcd loads for a block

  In front of the checks of a block, btcd collects the outpoints of its inputs that are not in
  the view yet. If the output comes from the block itself, btcd puts the outputs of that
  transaction into the view instead.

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

/-- btcd looks at one outpoint. The table is the view, and the list has the outpoints to load. -/
def CoinTable.need (txs : List Tx) (height i : Nat) (x : CoinTable × List OutPoint)
    (o : OutPoint) : CoinTable × List OutPoint :=
  match origin txs i o with
  | some tx => (x.1.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates, x.2)
  | none => if (x.1 o).isSome then x else (x.1, x.2 ++ [o])

/-- btcd looks at the inputs of the transactions of the list. Each comes with its number. -/
def CoinTable.needs (txs : List Tx) (height : Nat) (l : List (Tx × Nat))
    (x : CoinTable × List OutPoint) : CoinTable × List OutPoint :=
  l.foldl (fun x y => y.1.body.spends.foldl (CoinTable.need txs height y.2) x) x

/-- The view and the outpoints to load for a block. The coinbase transaction has no coins to
load. -/
def CoinTable.needAll (t : CoinTable) (txs : List Tx) (height : Nat) :
    CoinTable × List OutPoint :=
  CoinTable.needs txs height txs.tail.zipIdx (t, [])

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
theorem CoinTable.need_length (txs : List Tx) (height i : Nat) (x : CoinTable × List OutPoint)
    (o : OutPoint) : (CoinTable.need txs height i x o).2.length ≤ x.2.length + 1 := by
  unfold need
  split
  · exact Nat.le_succ _
  · split
    · exact Nat.le_succ _
    · simp

end BtcLean.Impl.ISA.BlockRules
