import BtcLean.Block.WitnessCommitment
import BtcLean.Impl.ISA.BlockRules.Forest

/-!
  # The leaves of the two merkle trees of a block

  The tree of the header has the ids of the transactions. The tree of the witness
  commitment has the ids with witnesses, and the first one is replaced by zero.
  btcd computes both roots with the same function, which has a flag.

  Checked claims:
  * `leaves_ids`, `leaves_witness`: these are the leaves of the two rules.
  * `forest_last`: the last leaf is a root if the number of leaves is odd.
  * `forest_take`: the roots of the full trees after one more transaction.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Impl.BitcoinCore

/-- The leaf of the transaction at the index `i`. -/
def leaf (witness : Bool) (i : Nat) (tx : Tx) : Hash256 :=
  if witness then (if i = 0 then 0 else tx.wtxid) else tx.txid

/-- The leaves of a tree. -/
def leaves (witness : Bool) (txs : List Tx) : List Hash256 := txs.mapIdx (leaf witness)

variable {witness : Bool} {txs : List Tx} {i : Nat} {tx : Tx}

/-- A leaf of the tree of the header. -/
theorem leaf_txid (no : witness = false) : leaf witness i tx = tx.txid := by
  rw [leaf, no, ite_eq_right Bool.false_ne_true]

/-- The first leaf of the tree of the witness commitment. -/
theorem leaf_zero (yes : witness = true) : leaf witness 0 tx = 0 := by
  rw [leaf, ite_eq_left yes, ite_eq_left rfl]

/-- The other leaves of this tree. -/
theorem leaf_wtxid (yes : witness = true) (later : i ≠ 0) : leaf witness i tx = tx.wtxid := by
  rw [leaf, ite_eq_left yes, ite_eq_right later]

/-- There is one leaf for each transaction. -/
theorem leaves_length : (leaves witness txs).length = txs.length := List.length_mapIdx

/-- One leaf. -/
theorem leaves_at (one : txs[i]? = some tx) :
    (leaves witness txs)[i]? = some (leaf witness i tx) := by
  rw [leaves, List.getElem?_mapIdx, one]
  rfl

/-- The leaves of the tree of the header. -/
theorem leaves_ids : leaves false txs = txs.map Tx.txid := by
  refine List.ext_getElem? fun i => ?_
  rw [leaves, List.getElem?_mapIdx, List.getElem?_map]
  rfl

/-- The leaves of the tree of the witness commitment. -/
theorem leaves_witness (some : txs ≠ []) : leaves true txs = 0 :: (txs.drop 1).map Tx.wtxid := by
  obtain ⟨tx, txs, rfl⟩ := List.exists_cons_of_ne_nil some
  rw [leaves, List.mapIdx_cons, List.drop_one, List.tail_cons]
  refine congrArg₂ _ rfl (List.ext_getElem? fun i => ?_)
  rw [List.getElem?_mapIdx, List.getElem?_map]
  rfl

private theorem encode_zero (n : Nat) :
    Serialize.encodeBitVecLE n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Serialize.encodeBitVecLE, List.replicate_succ, ← ih]
    simp

/-- The hash that takes the place of the first id with witnesses. -/
theorem hash_zero : (0 : Hash256).bytes = List.replicate 32 0 := encode_zero 32

/-- The roots after one more transaction. -/
theorem forest_take {n : Nat} {xs : List Hash256} {x : Hash256} (one : xs[n]? = some x) :
    carry n (forest (xs.take n)) x = forest (xs.take (n + 1)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp one
  rw [carry_forest _ _ _ (by simp; omega), List.take_concat_get']

/-- An odd number of nodes has its last node as the smallest root. -/
theorem forest_last {xs : List Hash256} {x : Hash256} (last : xs[xs.length - 1]? = some x)
    (odd : xs.length % 2 = 1) (many : xs.length ≠ 1) :
    ∃ rest, rest ≠ [] ∧ forest xs = x :: rest := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · simp at odd
  rw [List.concat_eq_append] at *
  simp only [List.length_append, List.length_singleton] at last odd many
  obtain rfl : y = x := by simpa using last
  refine ⟨_, fun none => ?_, forest_odd (by omega)⟩
  have := congrArg List.length (forest_nil none)
  rw [foldLevel_length, List.length_nil] at this
  omega

end BtcLean.Impl.ISA.BlockRules
