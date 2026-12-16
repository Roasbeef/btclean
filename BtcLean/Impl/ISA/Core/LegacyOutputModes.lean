import BtcLean.Impl.ISA.Core.LegacyOutputStream

/-!
  # Output positions in a regular legacy signing stream

  The missing-output SINGLE return precedes this stream. Once that
  branch has been excluded, the original index selects the final
  output in SINGLE even when ANYONECANPAY shortens the input vector.

  Checked claims:
  * The effective count never exceeds the original output count.
  * Only earlier SINGLE positions carry a blank output.
  * The count and each subsequent output extend the same signed stream.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash
open Spend

variable {body : TxBody} {i n : Nat} {method : UInt32}

/-- NONE has no outputs, SINGLE counts through the signed position
and every other base mode counts the original outputs. -/
def outputCount (body : TxBody) (i : Nat) (method : UInt32) : Nat :=
  if isNone method then 0 else if isSingle method then i + 1 else body.outputs.val.length

/-- The earlier SINGLE positions encode a blank amount and script. -/
def outputValue (i n : Nat) (method : UInt32) (x : TxOut) : TxOut :=
  if isSingle method ∧ n < i then blankOutput else x

/-- A regular output count fits the original vector. -/
theorem outputCount_valid (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) :
    outputCount body i method ≤ body.outputs.val.length := by
  unfold outputCount
  split
  · exact Nat.zero_le _
  split
  · rename_i single
    exact Nat.lt_of_not_ge fun missing => regular ⟨single, missing⟩
  exact le_rfl

/-- The count equals the number of outputs in the signed transaction. -/
theorem outputCount_eq (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (code : Script) : outputCount body i method =
      (LegacySigning.modified body i code method).outputs.val.length := by
  simp only [outputCount, LegacySigning.modified, LegacyOutputs.signing]
  split
  · rfl
  split
  · rename_i single
    have valid := Nat.lt_of_not_ge fun missing => regular ⟨single, missing⟩
    simp [LegacyOutputs.selected, Nat.min_eq_left valid]
  rfl

/-- Earlier SINGLE positions encode the blank output. -/
theorem output_blank (x : TxOut) (single : isSingle method) (earlier : n < i) :
    outputValue i n method x = blankOutput := ite_eq_left ⟨single, earlier⟩

/-- All other positions encode their original output. -/
theorem output_original (x : TxOut) (same : ¬(isSingle method ∧ n < i)) :
    outputValue i n method x = x := ite_eq_right same

/-- The output count follows the last effective input. -/
theorem output_start (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) (code : Script) :
    let b := LegacySigning.modified body i code method
    SerializerOutputs.bytes b 0 = SerializerInputs.bytes b (inputCount body method) ++
      CompactSize.encode (UInt64.ofNat (outputCount body i method)) := by
  intro b
  rw [SerializerOutputs.start, SerializerInputs.bytes, inputCount_eq valid code,
    outputCount_eq regular code, List.take_length,
    List.append_assoc (Codec.encode b.version) (CompactSize.encode _)]
  rfl

/-- Every active position contributes its amount, count and raw script bytes. -/
theorem output_step (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) (code : Script)
    (active : n < outputCount body i method) :
    let b := LegacySigning.modified body i code method
    let x := outputValue i n method
      (body.outputs.val[n]'(active.trans_le (outputCount_valid regular)))
    SerializerOutputs.bytes b (n + 1) = SerializerOutputs.bytes b n ++
      Codec.encode x.value ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
      x.scriptPubKey.code.val := by
  intro b x
  have here : n < b.outputs.val.length := by rwa [← outputCount_eq regular code]
  have atRow : b.outputs.val[n] = x := by
    dsimp only [b, x, LegacySigning.modified, LegacyOutputs.signing, outputValue] at here ⊢
    split at here
    · exact False.elim (Nat.not_lt_zero _ here)
    rename_i keep
    simp only [keep]
    by_cases one : isSingle method
    · simp [one, LegacyOutputs.selected]
    simp [one]
  rw [SerializerOutputs.step here, atRow, SerializerOutputs.fields]
  simp only [List.append_assoc]

end BtcLean.Impl.ISA.Core.Legacy
