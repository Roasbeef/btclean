import BtcLean.Impl.ISA.Spend.SerializerInputs
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # The size of a serialized transaction

  The length of the entire serialization bounds each count, each script and
  each prefix that the serializer reaches. The edited transaction of a legacy
  signature is not much longer than the original one.
-/

namespace BtcLean.Impl.ISA.Spend.SerializerSize

open BtcLean.Serialize BtcLean.Script.Sighash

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

private theorem count_pos (n : UInt64) : 1 ≤ (CompactSize.encode n).length := by
  unfold CompactSize.encode
  repeat' split
  all_goals exact Nat.succ_le_succ (Nat.zero_le _)

private theorem dropped (xs : List α) (n : Nat) :
    (encodeElems (xs.drop n)).length ≤ (encodeElems xs).length := by
  induction xs generalizing n with
  | nil => rw [List.drop_nil]
  | cons a xs ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      rw [List.drop_succ_cons, encodeElems, List.length_append]
      exact (ih n).trans (Nat.le_add_left _ _)

private theorem mapped (xs : List α) (f : Nat → α → α)
    (small : ∀ j x, (Codec.encode (f j x)).length ≤ (Codec.encode x).length) :
    (encodeElems (xs.mapIdx f)).length ≤ (encodeElems xs).length := by
  induction xs generalizing f with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [List.mapIdx_cons, encodeElems, encodeElems, List.length_append, List.length_append]
    exact Nat.add_le_add (small 0 a) (ih _ fun j => small (j + 1))

/-- One entry may grow by a fixed number of bytes. -/
private theorem grown {i extra : Nat} (xs : List α) (f : Nat → α → α)
    (small : ∀ j x, (Codec.encode (f j x)).length ≤
      (Codec.encode x).length + if j = i then extra else 0) :
    (encodeElems (xs.mapIdx f)).length ≤ (encodeElems xs).length + extra := by
  induction xs generalizing f i with
  | nil => exact Nat.le_add_right _ _
  | cons a xs ih =>
    rw [List.mapIdx_cons, encodeElems, encodeElems, List.length_append, List.length_append]
    have head := small 0 a
    cases i with
    | zero =>
      have tail := mapped xs (fun j => f (j + 1)) fun j x => by simpa using small (j + 1) x
      simp only [↓reduceIte] at head
      omega
    | succ i =>
      have tail := ih (fun j => f (j + 1)) fun j x => by simpa using small (j + 1) x
      simp only [show ¬0 = i + 1 by omega, ↓reduceIte] at head
      omega

private theorem counts (xs : CountedList α) : (Codec.encode xs).length ≤
    9 + (encodeElems xs.val).length ∧ 1 + (encodeElems xs.val).length ≤
      (Codec.encode xs).length := by
  have le := CompactSize.encode_length_le (UInt64.ofNat xs.val.length)
  have pos := count_pos (UInt64.ofNat xs.val.length)
  change (encodeCountedList xs).length ≤ _ ∧ _ ≤ (encodeCountedList xs).length
  rw [encodeCountedList, List.length_append]
  omega

/-- The edits for a legacy signature add at most the script code and a few
bytes for counts. -/
theorem modified {index : Nat} {code : Script} {hashType : UInt32} :
    (Codec.encode (LegacySigning.modified body index code hashType)).length ≤
      (Codec.encode body).length + code.code.val.length + 24 := by
  have ins : (encodeElems (LegacyInputs.signing code index hashType body.inputs).val).length ≤
      (encodeElems body.inputs.val).length + (code.code.val.length + 8) := by
    have whole : (encodeElems (LegacyInputs.patched code index hashType body.inputs).val).length ≤
        (encodeElems body.inputs.val).length + (code.code.val.length + 8) := by
      rw [LegacyInputs.patched_eq]
      refine grown (i := index) _ _ fun j x => ?_
      have seq (v : UInt32) : (Codec.encode v).length = 4 := encodeBitVecLE_length 4 _
      have le := CompactSize.encode_length_le (UInt64.ofNat code.code.val.length)
      have pos := count_pos (UInt64.ofNat x.scriptSig.code.val.length)
      rw [SerializerInputs.fields, SerializerInputs.fields]
      simp only [List.length_append, seq, LegacyInputs.replace, beq_iff_eq]
      split
      · omega
      have none : (CompactSize.encode (UInt64.ofNat emptyScript.code.val.length)).length = 1 := by
        decide
      have zero : emptyScript.code.val.length = 0 := rfl
      omega
    unfold LegacyInputs.signing
    dsimp only
    split
    · exact ((taken _ _).trans (dropped _ _)).trans whole
    exact whole
  have outs : (encodeElems (LegacyOutputs.signing index hashType body.outputs).val).length ≤
      (encodeElems body.outputs.val).length := by
    unfold LegacyOutputs.signing
    split
    · exact Nat.zero_le _
    split
    · refine (mapped _ _ fun j x => ?_).trans (taken _ _)
      split
      · have pos := count_pos (UInt64.ofNat x.scriptPubKey.code.val.length)
        have amount : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
        have blank : (Codec.encode blankOutput).length = 9 := by decide
        rw [blank, SerializerOutputs.fields]
        simp only [List.length_append]
        omega
      exact le_rfl
    exact le_rfl
  have a := counts (LegacyInputs.signing code index hashType body.inputs)
  have b := counts (LegacyOutputs.signing index hashType body.outputs)
  have c := counts body.inputs
  have d := counts body.outputs
  change (Codec.encode body.version ++
    (Codec.encode (LegacyInputs.signing code index hashType body.inputs) ++
      (Codec.encode (LegacyOutputs.signing index hashType body.outputs) ++
        Codec.encode body.lockTime))).length ≤ (Codec.encode body.version ++
    (Codec.encode body.inputs ++ (Codec.encode body.outputs ++
      Codec.encode body.lockTime))).length + _ + _
  simp only [List.length_append]
  omega

end BtcLean.Impl.ISA.Spend.SerializerSize
