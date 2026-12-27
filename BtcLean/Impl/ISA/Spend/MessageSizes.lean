import BtcLean.Impl.ISA.Spend.BodyShort

/-!
  # The sizes of the messages that newTxSigHashes hashes

  newTxSigHashes hashes the outputs, the outpoints and the sequence numbers of
  a transaction, and the amounts and the scripts of the outputs that it spends.

  Checked claims:
  * For a transaction within the size limits, each message has at most 4 MiB, if
    the spent scripts together have at most 1 MiB.
-/

namespace BtcLean.Impl.ISA.Spend

open Serialize

/-- A list of elements with a common bound on the fixed part of each encoding. -/
theorem elems_size {α : Type} [Codec α] {fixed : Nat} {size : α → Nat}
    (one : ∀ x : α, (Codec.encode x).length ≤ fixed + size x) (xs : List α) :
    (encodeElems xs).length ≤ fixed * xs.length + (xs.map size).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := one x
    rw [encodeElems, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    lia

/-- The sum of zeros. -/
private theorem sum_zero {α : Type} (xs : List α) : (xs.map fun _ => 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]

/-- A script with its length prefix. -/
private theorem script_size (s : Script) :
    (Codec.encode s).length ≤ 9 + s.code.val.length := by
  change (encodeCountedList s.code).length ≤ _
  have := CompactSize.encode_length_le (UInt64.ofNat s.code.val.length)
  simp only [encodeCountedList, Packed.encodeElems_uint8, List.length_append]
  omega

namespace TxLimits

variable {body : TxBody}

/-- The message of the outputs. -/
theorem output_bytes (h : TxLimits body) :
    (encodeElems body.outputs.val).length ≤ 2 ^ 22 := by
  have all := elems_size (fixed := 17) (size := fun x : TxOut => x.scriptPubKey.code.val.length)
    (fun x => by
      have := script_size x.scriptPubKey
      change (Codec.encode x.value ++ Codec.encode x.scriptPubKey).length ≤ _
      have a : (Codec.encode x.value).length = 8 := rfl
      simp only [List.length_append, a]
      omega) body.outputs.val
  have := h.outputs
  have := h.locking
  omega

/-- The message of the outpoints. -/
theorem point_bytes (h : TxLimits body) :
    (encodeElems (body.inputs.val.map (·.prevout))).length ≤ 2 ^ 22 := by
  have all := elems_size (fixed := 36) (size := fun _ : OutPoint => 0) (fun x => by
    change (Codec.encode x.txid ++ Codec.encode x.vout).length ≤ _
    have a : (Codec.encode x.vout).length = 4 := rfl
    simp only [List.length_append, Bytes.encode_length, a]
    omega) (body.inputs.val.map (·.prevout))
  rw [sum_zero, List.length_map] at all
  have := h.inputs
  omega

/-- The message of the sequence numbers. -/
theorem number_bytes (h : TxLimits body) :
    (encodeElems (body.inputs.val.map (·.sequence))).length ≤ 2 ^ 22 := by
  have all := elems_size (fixed := 4) (size := fun _ : UInt32 => 0) (fun _ => le_rfl)
    (body.inputs.val.map (·.sequence))
  rw [sum_zero, List.length_map] at all
  have := h.inputs
  omega

end TxLimits

variable {outs : List TxOut}

/-- The message of the spent amounts. -/
theorem amount_bytes (few : outs.length ≤ 2 ^ 15) :
    (encodeElems (outs.map TxOut.value)).length ≤ 2 ^ 22 := by
  have all := elems_size (fixed := 8) (size := fun _ : UInt64 => 0) (fun _ => le_rfl)
    (outs.map TxOut.value)
  rw [sum_zero, List.length_map] at all
  omega

/-- The message of the spent scripts, for scripts with at most `n` bytes together. -/
theorem scripts_bytes {n : Nat}
    (long : (outs.map (·.scriptPubKey.code.val)).flatten.length ≤ n) :
    (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ 9 * outs.length + n := by
  have all := elems_size (fixed := 9) (size := fun x : Script => x.code.val.length) script_size
    (outs.map TxOut.scriptPubKey)
  rw [List.length_map, List.map_map] at all
  rw [List.length_flatten, List.map_map] at long
  change _ ≤ _ + (outs.map (fun x => x.scriptPubKey.code.val.length)).sum at all
  change (outs.map (fun x => x.scriptPubKey.code.val.length)).sum ≤ _ at long
  omega

/-- The message of the spent scripts, for scripts with at most 1 MiB together. -/
theorem script_bytes (few : outs.length ≤ 2 ^ 15)
    (long : (outs.map (·.scriptPubKey.code.val)).flatten.length ≤ 2 ^ 20) :
    (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ 2 ^ 22 :=
  (scripts_bytes long).trans (by omega)

end BtcLean.Impl.ISA.Spend
