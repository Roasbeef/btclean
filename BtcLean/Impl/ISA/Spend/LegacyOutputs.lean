import BtcLean.Script.Sighash.Legacy

/-!
  # The output vector copied for legacy signing

  SINGLE keeps the original record at the signed index, blanks the
  prefix and discards the suffix. The index is a position even when
  multiple transaction outputs are identical.

  Checked claims:
  * The modified vector has the exact surviving records in order.
  * Its wire encoding equals the output field of the signing preimage
    outside the missing-output SINGLE branch.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyOutputs

open BtcLean.Script.Sighash BtcLean.Serialize

/-- Shortening the copied slice through the selected index, then
blanking each earlier record, models the two SINGLE updates. -/
def selected (index : Nat) (outputs : CountedList TxOut) : CountedList TxOut :=
  ⟨(outputs.val.take (index + 1)).mapIdx fun j x =>
    if j < index then blankOutput else x,
    by rw [List.length_mapIdx]; exact (List.length_take_le' _ _).trans_lt outputs.property⟩

/-- NONE drops every output. SINGLE uses the shortened and blanked
slice. All other modes leave the original ordered vector intact. -/
def signing (index : Nat) (hashType : UInt32) (outputs : CountedList TxOut) :
    CountedList TxOut :=
  if isNone hashType then ⟨[], by decide⟩
  else if isSingle hashType then selected index outputs
  else outputs

variable {index : Nat} {hashType : UInt32} {outputs : CountedList TxOut}

/-- With an in-range signing index, the SINGLE vector consists of
exactly that many blank outputs followed by the original indexed one. -/
theorem selected_eq (valid : index < outputs.val.length) :
    (selected index outputs).val =
      List.replicate index blankOutput ++ [outputs.val[index]] := by
  apply List.ext_getElem
  · simp [selected, Nat.min_eq_left valid]
  intro j hj hk
  simp only [selected, List.getElem_mapIdx, List.getElem_take]
  by_cases lt : j < index
  · rw [ite_eq_left lt, List.getElem_append_left (by simpa), List.getElem_replicate]
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hk
  have equal : j = index := by omega
  subst j
  rw [List.getElem_append_right (by simp)]
  simp

private theorem encodeSelected (x : TxOut) (n : Nat) :
    encodeElems (List.replicate n blankOutput ++ [x]) =
      (List.replicate n (Codec.encode blankOutput)).flatten ++ Codec.encode x := by
  induction n with
  | zero => simp [encodeElems]
  | succ n ih => simp [List.replicate_succ, encodeElems, ih, List.append_assoc]

/-- The ordinary signing transaction's output bytes agree with the
independently defined output field for the selected hash type. -/
theorem encode_signing (regular : ¬(isSingle hashType ∧ outputs.val.length ≤ index)) :
    Codec.encode (signing index hashType outputs) = legacyOutputs outputs index hashType := by
  unfold signing legacyOutputs
  split
  · rfl
  split
  next single =>
    have valid := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    rw [List.getElem?_eq_getElem valid]
    change encodeCountedList (selected index outputs) = _
    rw [encodeCountedList, selected_eq valid, encodeSelected]
    simp [List.append_assoc]
  rfl

end BtcLean.Impl.ISA.Spend.LegacyOutputs
