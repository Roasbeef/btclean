import BtcLean.Impl.ISA.Spend.LegacyInputs

/-!
  # Serializing the copied legacy inputs

  The comparison uses the ordinary transaction wire codec, including
  its CompactSize input count. The script bytes and the signed slot
  are supplied separately from the original input vector.

  Checked claims:
  * Every modified record encodes its legacy preimage contribution.
  * The complete counted vector agrees with Sighash.legacyInputs
    for all methods, including ANYONECANPAY.
  * The original and shortened key-hash scripts satisfy the premise.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyInputs

open BtcLean.Script.Sighash BtcLean.Serialize

variable {code : Script} {index : Nat} {hashType : UInt32} {body : TxBody}
  {hash sig : List UInt8}

/-- The ordinary codec reproduces one legacy preimage record once
the processed script's encoding agrees with the separator filter. -/
theorem encode_replace (same : serializeLegacyScriptCode code.code.val = Codec.encode code)
    (index : Nat) (hashType : UInt32) (j : Nat) (x : TxIn) :
    Codec.encode (replace code index hashType j x) =
      serializeLegacyInput code.code.val (isNone hashType || isSingle hashType)
        (j == index) (x.prevout, x.sequence) := by
  change Codec.encode x.prevout ++
    (Codec.encode (if j == index then code else emptyScript) ++
      Codec.encode (if !(j == index) && (isNone hashType || isSingle hashType)
        then (0 : UInt32) else x.sequence)) = _
  rw [serializeLegacyInput, List.append_assoc, same]
  split <;> rfl

private theorem records (xs : List TxIn) :
    encodeElems xs = (xs.map Codec.encode).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [encodeElems, ih, List.map_cons, List.flatten_cons]

/-- Encoding the modified counted vector agrees with the independent
legacy input projection for every method at a valid input index. -/
theorem encode_signing (valid : index < body.inputs.val.length)
    (same : serializeLegacyScriptCode code.code.val = Codec.encode code) :
    Codec.encode (signing code index hashType body.inputs) =
      legacyInputs code.code.val (inputCommitments body) index hashType := by
  change encodeCountedList _ = _
  by_cases one : anyoneCanPay hashType = true
  · rw [encodeCountedList, signing_single one valid, legacyInputs]
    simp only [one, ↓reduceIte, inputCommitments_getElem?, List.getElem?_eq_getElem valid,
      Option.map_some, encodeElems, List.append_nil]
    have item := encode_replace same index hashType index body.inputs.val[index]
    rw [selected, beq_self_eq_true] at item
    rw [item]
    rfl
  rw [encodeCountedList, legacyInputs]
  simp only [signing, one, Bool.false_eq_true, ↓reduceIte, patched_eq, List.length_zipIdx,
    inputCommitments,
    List.length_map, records, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  exact encode_replace same index hashType x.2 x.1

/-- The actual signature-deletion result fits one counted script. -/
def keyHashScript (hash sig : List UInt8) (size : hash.length = 20) : Script :=
  ⟨⟨keyHashCode hash sig, by rw [keyHashCode_length size]; split <;> decide⟩⟩

/-- Both key-hash forms retain their script and length after the
legacy separator pass, including any 0xab within pushed data. -/
theorem keyHash_encoded (size : hash.length = 20) :
    serializeLegacyScriptCode (keyHashCode hash sig) =
      Codec.encode (keyHashScript hash sig size) := by
  obtain ⟨count, retained⟩ := keyHashCode_separators (sig := sig) size
  rw [serializeLegacyScriptCode, count, Nat.sub_zero, retained]
  exact serializeScriptCode_eq_encode (keyHashScript hash sig size)

/-- The copied P2PKH input vector encodes the exact legacy inputs
for the signed scriptCode, selected input and method. -/
theorem keyHash_inputs (size : hash.length = 20) (valid : index < body.inputs.val.length) :
    Codec.encode (signing (keyHashScript hash sig size) index hashType body.inputs) =
      legacyInputs (keyHashCode hash sig) (inputCommitments body) index hashType :=
  encode_signing valid (keyHash_encoded size)

end BtcLean.Impl.ISA.Spend.LegacyInputs
