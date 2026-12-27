import BtcLean.Impl.ISA.BlockRules.Sizes

/-!
  # The bytes of one transaction in a block

  Checked claims:
  * `block_cut`: the serialization of a block has the one of each transaction.
    It starts behind the header, the count and the transactions before it.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Serialize

/-- The place of the transaction behind `front` in a block of `n` transactions. -/
def txPlace (n : Nat) (front : List Tx) : Nat :=
  80 + width n + (front.map fun tx => (Codec.encode tx).length).sum

/-- The next place. -/
theorem txPlace_append (n : Nat) (front : List Tx) (tx : Tx) :
    txPlace n (front ++ [tx]) = txPlace n front + (Codec.encode tx).length := by
  simp only [txPlace, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

private theorem elems_append (xs ys : List Tx) :
    encodeElems (xs ++ ys) = encodeElems xs ++ encodeElems ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, encodeElems, ih, List.append_assoc]

/-- The bytes of a block around one transaction. -/
theorem block_cut {b : BtcLean.Block} {front rest : List Tx} {tx : Tx}
    (h : b.txs.val = front ++ tx :: rest) :
    ∃ u v, Codec.encode b = u ++ (Codec.encode tx ++ v) ∧
      u.length = txPlace b.txs.val.length front := by
  refine ⟨Codec.encode b.header ++ (CompactSize.encode (UInt64.ofNat b.txs.val.length) ++
    encodeElems front), encodeElems rest, ?_, ?_⟩
  · change Codec.encode b.header ++ encodeCountedList b.txs = _
    rw [encodeCountedList, h, elems_append]
    simp only [encodeElems, List.append_assoc]
  · have size := block_size b
    have whole : b.size = (Codec.encode b.header).length + (Codec.encode b.txs).length :=
      List.length_append
    rw [list_length] at whole
    rw [List.length_append, List.length_append, width_eq b.txs.2, elems_length, txPlace]
    omega

end BtcLean.Impl.ISA.BlockRules
