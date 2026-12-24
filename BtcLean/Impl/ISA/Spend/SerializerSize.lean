import BtcLean.Impl.ISA.Spend.SerializerInputs
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # The size of a serialized transaction

  The length of the entire serialization bounds each count, each script and
  each prefix that the serializer reaches.
-/

namespace BtcLean.Impl.ISA.Spend.SerializerSize

open BtcLean.Serialize

variable {α : Type} [Codec α] {body : TxBody} {n : Nat}

private theorem member {xs : List α} {x : α} (mem : x ∈ xs) :
    (Codec.encode x).length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [encodeElems, List.length_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_add_right _ _
    exact (ih mem).trans (Nat.le_add_left _ _)

private theorem taken (xs : List α) (n : Nat) :
    (encodeElems (xs.take n)).length ≤ (encodeElems xs).length := by
  induction xs generalizing n with
  | nil => rw [List.take_nil]
  | cons a xs ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [List.take_succ_cons, encodeElems, encodeElems, List.length_append, List.length_append]
      exact Nat.add_le_add_left (ih n) _

private theorem counted {xs : List α} (pos : ∀ x : α, 1 ≤ (Codec.encode x).length) :
    xs.length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [encodeElems, List.length_append, List.length_cons]
    have := pos a
    omega

/-- A prefix that ends in the inputs is no longer than the body. -/
theorem inputs_prefix : (SerializerInputs.bytes body n).length ≤ (Codec.encode body).length := by
  rw [← SerializerInputs.complete, SerializerInputs.bytes, SerializerInputs.bytes, List.take_length]
  have := taken body.inputs.val n
  simp only [List.length_append]
  omega

/-- A prefix that ends in the outputs is no longer than the body. -/
theorem outputs_prefix : (SerializerOutputs.bytes body n).length ≤ (Codec.encode body).length := by
  rw [← SerializerOutputs.complete, SerializerOutputs.bytes, SerializerOutputs.bytes,
    List.take_length]
  have := taken body.outputs.val n
  simp only [List.length_append]
  omega

private theorem inputs_part :
    (encodeElems body.inputs.val).length ≤ (Codec.encode body).length := by
  rw [← SerializerInputs.complete, SerializerInputs.bytes, List.take_length]
  simp only [List.length_append]
  omega

private theorem outputs_part :
    (encodeElems body.outputs.val).length ≤ (Codec.encode body).length := by
  rw [← SerializerOutputs.complete, SerializerOutputs.bytes, List.take_length]
  simp only [List.length_append]
  omega

/-- The number of inputs. -/
theorem inputs : body.inputs.val.length ≤ (Codec.encode body).length := by
  refine (counted fun x => ?_).trans inputs_part
  have seq : (Codec.encode x.sequence).length = 4 := encodeBitVecLE_length 4 _
  rw [SerializerInputs.fields]
  simp only [List.length_append]
  omega

/-- The number of outputs. -/
theorem outputs : body.outputs.val.length ≤ (Codec.encode body).length := by
  refine (counted fun x => ?_).trans outputs_part
  have amount : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
  rw [SerializerOutputs.fields]
  simp only [List.length_append]
  omega

/-- The length of an unlocking script. -/
theorem unlock (lt : n < body.inputs.val.length) :
    body.inputs.val[n].scriptSig.code.val.length ≤ (Codec.encode body).length := by
  refine le_trans ?_ ((member (List.getElem_mem lt)).trans inputs_part)
  rw [SerializerInputs.fields]
  simp only [List.length_append]
  omega

/-- The length of a locking script. -/
theorem lock (lt : n < body.outputs.val.length) :
    body.outputs.val[n].scriptPubKey.code.val.length ≤ (Codec.encode body).length := by
  refine le_trans ?_ ((member (List.getElem_mem lt)).trans outputs_part)
  rw [SerializerOutputs.fields]
  simp only [List.length_append]
  omega

end BtcLean.Impl.ISA.Spend.SerializerSize
