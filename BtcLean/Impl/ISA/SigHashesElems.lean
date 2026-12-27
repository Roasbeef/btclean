import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Script.Sighash.Taproot

/-!
  # The bytes that btcd hashes for a whole transaction

  btcd's newTxSigHashes hashes the outpoints, the sequence numbers and the
  outputs of a transaction, and the amounts and the locking scripts of the spent
  outputs. Each hash covers the encodings of one list, which a loop writes to a
  buffer one after the other.

  Checked claims:
  * The bytes after one more turn of the loop are the old bytes and the next
    encoding.
  * The bytes of a part of the list are not longer than those of the list.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Script.Sighash BtcLean.Serialize

variable {α β : Type} [Codec α] [Codec β] {xs ys : List α} {k : Nat}

/-- The encodings of two lists one after the other. -/
theorem elems_append : encodeElems (xs ++ ys) = encodeElems xs ++ encodeElems ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, encodeElems, ih, encodeElems, List.append_assoc]

/-- One more turn of the loop. -/
theorem elems_step (lt : k < xs.length) :
    encodeElems (xs.take (k + 1)) = encodeElems (xs.take k) ++ Codec.encode xs[k] := by
  rw [List.take_succ_eq_append_getElem lt, elems_append]
  exact congrArg (_ ++ ·) (List.append_nil _)

/-- The first bytes are not longer than all bytes. -/
theorem elems_take_le : (encodeElems (xs.take k)).length ≤ (encodeElems xs).length := by
  conv_rhs => rw [← List.take_append_drop k xs, elems_append, List.length_append]
  exact Nat.le_add_right _ _

/-- The bytes after the next turn are not longer than all bytes. -/
theorem elems_next_le (lt : k < xs.length) :
    (encodeElems (xs.take k)).length + (Codec.encode xs[k]).length ≤ (encodeElems xs).length := by
  have le := elems_take_le (xs := xs) (k := k + 1)
  rwa [elems_step lt, List.length_append] at le

/-- The outpoints of all inputs. -/
theorem commitments_fst (body : TxBody) :
    (inputCommitments body).map Prod.fst = body.inputs.val.map (·.prevout) := by
  rw [inputCommitments, List.map_map]
  rfl

/-- The sequence numbers of all inputs. -/
theorem commitments_snd (body : TxBody) :
    (inputCommitments body).map Prod.snd = body.inputs.val.map (·.sequence) := by
  rw [inputCommitments, List.map_map]
  rfl

end BtcLean.Impl.ISA.SigHashes
