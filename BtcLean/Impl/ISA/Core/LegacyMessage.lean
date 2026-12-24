import BtcLean.Impl.ISA.Core.LegacyInputModes
import BtcLean.Impl.ISA.Core.LegacyOutputModes
import BtcLean.Impl.ISA.Core.ScriptPieces

/-!
  # The legacy preimage in the order of the writes

  SignatureHash writes one input after the other and then one output after
  the other. The script code is an arbitrary byte list here. It need not
  be the code of a standard output.

  Checked claims:
  * The records written by both loops add up to the reference vectors.
  * The message stays far below the length limit of SHA-256.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash

variable {code : List UInt8} {body : TxBody} {i j n : Nat} {method : UInt32}

/-- What the serializer writes at input position `j`. -/
def inputRecord (code : List UInt8) (body : TxBody) (i : Nat) (method : UInt32) (j : Nat) :
    List UInt8 :=
  match body.inputs.val[inputSource i j method]? with
  | some x => serializeLegacyInput code (isNone method || isSingle method)
      (j == selectedInput i method) (x.prevout, x.sequence)
  | none => []

/-- The first `j` inputs of the preimage. -/
def inputRecords (code : List UInt8) (body : TxBody) (i : Nat) (method : UInt32) (j : Nat) :
    List UInt8 :=
  (List.range j).flatMap (inputRecord code body i method)

/-- What the serializer writes at output position `n`. -/
def outputRecord (body : TxBody) (i : Nat) (method : UInt32) (n : Nat) : List UInt8 :=
  match body.outputs.val[n]? with
  | some x => Codec.encode (outputValue i n method x)
  | none => []

/-- The first `n` outputs of the preimage. -/
def outputRecords (body : TxBody) (i : Nat) (method : UInt32) (n : Nat) : List UInt8 :=
  (List.range n).flatMap (outputRecord body i method)

/-- One more input. -/
theorem inputRecords_succ : inputRecords code body i method (j + 1) =
    inputRecords code body i method j ++ inputRecord code body i method j := by
  simp [inputRecords, List.range_succ]

/-- One more output. -/
theorem outputRecords_succ : outputRecords body i method (n + 1) =
    outputRecords body i method n ++ outputRecord body i method n := by
  simp [outputRecords, List.range_succ]

private theorem flat_range {α : Type} (xs : List α) (f : Nat → α → List UInt8) :
    (List.range xs.length).flatMap (fun k => match xs[k]? with
      | some x => f k x
      | none => []) = (xs.zipIdx.map fun e => f e.2 e.1).flatten := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.zipIdx_append, List.map_append, List.flatten_append, ← ih]
    congr 1
    · refine List.flatMap_congr fun k mem => ?_
      rw [List.getElem?_append_left (List.mem_range.mp mem)]
    · simp

/-- All records with their count form the reference input vector. -/
theorem inputs_all (valid : i < body.inputs.val.length) :
    CompactSize.encode (UInt64.ofNat (inputCount body method)) ++
      inputRecords code body i method (inputCount body method) =
        legacyInputs code (inputCommitments body) i method := by
  have at_ (k : Nat) : (inputCommitments body)[k]? =
      body.inputs.val[k]?.map fun x => (x.prevout, x.sequence) := by simp [inputCommitments]
  unfold legacyInputs
  by_cases one : anyoneCanPay method = true
  · simp only [one, ↓reduceIte, at_, List.getElem?_eq_getElem valid, Option.map_some, inputCount,
      inputRecords, List.range_one, List.flatMap_singleton, inputRecord, inputSource,
      selectedInput, BEq.rfl]
    rfl
  · have none := Bool.eq_false_of_ne_true one
    have len : (inputCommitments body).length = body.inputs.val.length := by
      simp [inputCommitments]
    simp only [none, Bool.false_eq_true, ↓reduceIte, inputCount]
    rw [← flat_range (inputCommitments body) fun k x =>
      serializeLegacyInput code (isNone method || isSingle method) (k == i) x, len]
    congr 1
    refine List.flatMap_congr fun k _ => ?_
    simp only [inputRecord, inputSource, selectedInput, none, Bool.false_eq_true, ↓reduceIte, at_]
    cases body.inputs.val[k]? <;> rfl

/-- All records with their count form the reference output vector. -/
theorem outputs_all (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) :
    CompactSize.encode (UInt64.ofNat (outputCount body i method)) ++
      outputRecords body i method (outputCount body i method) =
        legacyOutputs body.outputs i method := by
  unfold legacyOutputs
  by_cases none : isNone method = true
  · simp only [none, ↓reduceIte, outputCount, outputRecords, List.range_zero, List.flatMap_nil,
      List.append_nil]
    rfl
  have noNone := Bool.eq_false_of_ne_true none
  by_cases single : isSingle method = true
  · have valid : i < body.outputs.val.length := Nat.lt_of_not_ge fun miss => regular ⟨single, miss⟩
    simp only [noNone, single, Bool.false_eq_true, ↓reduceIte, outputCount, outputRecords_succ,
      List.getElem?_eq_getElem valid, List.append_assoc]
    congr 2
    · rw [outputRecords, List.flatMap_def]
      congr 1
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x mem => ?_⟩
      obtain ⟨k, lt, rfl⟩ := List.mem_map.mp mem
      have lt := List.mem_range.mp lt
      rw [outputRecord, List.getElem?_eq_getElem (lt.trans valid)]
      dsimp only
      rw [output_blank _ single lt]
    · rw [outputRecord, List.getElem?_eq_getElem valid]
      dsimp only
      rw [output_original _ (by omega)]
  · have noSingle := Bool.eq_false_of_ne_true single
    simp only [noNone, noSingle, Bool.false_eq_true, ↓reduceIte, outputCount]
    change _ = CompactSize.encode _ ++ encodeElems body.outputs.val
    congr 1
    have flat (xs : List TxOut) : encodeElems xs = (xs.map Codec.encode).flatten := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [encodeElems, ih, List.map_cons, List.flatten_cons]
    rw [flat, ← List.zipIdx_map_fst 0 body.outputs.val, List.map_map, List.zipIdx_map_fst]
    refine Eq.trans ?_ (flat_range body.outputs.val fun _ x => Codec.encode x)
    refine List.flatMap_congr fun k _ => ?_
    unfold outputRecord
    cases body.outputs.val[k]? with
    | none => rfl
    | some x => dsimp only; rw [output_original _ fun h => single h.1]

/-- The copy without separators is not longer than the script. -/
theorem copy_le (code : List UInt8) : (removeCodeSeparators code).length ≤ code.length := by
  induction size : code.length using Nat.strongRecOn generalizing code with
  | _ n ih =>
    cases read : Scan.read code with
    | none =>
      rw [(separators_none read).2, List.length_take]
      omega
    | some pair =>
      obtain ⟨tail, more, fit, -, copy, -⟩ := separators_some read
      have := ih pair.2.length (by rw [tail, List.length_drop]; omega) pair.2 rfl
      rw [tail, List.length_drop] at this
      rw [copy, tail, List.length_append]
      split
      · rw [List.length_nil]
        omega
      · rw [List.length_take]
        omega

/-- One input adds at most the script code and 64 more bytes. -/
theorem inputRecord_le : (inputRecord code body i method j).length ≤ 64 + code.length := by
  unfold inputRecord
  split
  · rename_i x _
    have script : (serializeLegacyScriptCode code).length ≤ 9 + code.length := by
      have := CompactSize.encode_length_le (UInt64.ofNat (code.length - countCodeSeparators code))
      have := copy_le code
      rw [serializeLegacyScriptCode, List.length_append]
      omega
    have point : (Codec.encode x.prevout).length = 36 := by
      change (x.prevout.txid.bytes ++ Codec.encode x.prevout.vout).length = 36
      rw [List.length_append, x.prevout.txid.property]
      rfl
    have last (v : UInt32) : (Codec.encode v).length = 4 := rfl
    rw [serializeLegacyInput, List.length_append, List.length_append, point, last]
    split
    · omega
    · change 36 + 1 + 4 ≤ _
      omega
  · exact Nat.zero_le _

/-- A length bound for the first `j` inputs. -/
theorem inputRecords_le :
    (inputRecords code body i method j).length ≤ j * (64 + code.length) := by
  induction j with
  | zero => simp [inputRecords]
  | succ j ih =>
    have := inputRecord_le (code := code) (body := body) (i := i) (method := method) (j := j)
    rw [inputRecords_succ, List.length_append, Nat.succ_mul]
    omega

/-- One output adds at most its script and 64 more bytes. -/
theorem outputRecord_le {most : Nat}
    (small : ∀ x ∈ body.outputs.val, x.scriptPubKey.code.val.length ≤ most) :
    (outputRecord body i method n).length ≤ 64 + most := by
  have size (x : TxOut) : (Codec.encode x).length ≤ 64 + x.scriptPubKey.code.val.length := by
    change (Codec.encode x.value ++ Codec.encode x.scriptPubKey).length ≤ _
    rw [← serializeScriptCode_eq_encode, serializeScriptCode, List.length_append,
      List.length_append, show (Codec.encode x.value).length = 8 from rfl]
    have := CompactSize.encode_length_le (UInt64.ofNat x.scriptPubKey.code.val.length)
    omega
  unfold outputRecord
  split
  · rename_i x found
    have := small x (List.mem_of_getElem? found)
    unfold outputValue
    split
    · refine (size blankOutput).trans ?_
      exact Nat.add_le_add_left (Nat.zero_le _) 64
    · exact (size x).trans (by omega)
  · exact Nat.zero_le _

/-- A length bound for the first `n` outputs. -/
theorem outputRecords_le {most : Nat}
    (small : ∀ x ∈ body.outputs.val, x.scriptPubKey.code.val.length ≤ most) :
    (outputRecords body i method n).length ≤ n * (64 + most) := by
  induction n with
  | zero => simp [outputRecords]
  | succ n ih =>
    have := outputRecord_le (i := i) (method := method) (n := n) small
    rw [outputRecords_succ, List.length_append, Nat.succ_mul]
    omega

end BtcLean.Impl.ISA.Core.Legacy
