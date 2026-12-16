import BtcLean.Impl.ISA.Spend.SerializerInputs

/-!
  # The input count at the start of Core's legacy signing stream

  The version and count precede every serialized input. ANYONECANPAY
  selects one input. All other methods count the original vector.
  Each completed record extends this same independent prefix.

  Checked claims:
  * The active count agrees with the modified input vector for every valid index.
  * The initial prefix agrees with the independent signing preimage.
  * Every processed P2PKH record prefix agrees for ordinary signing modes.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash
open Spend

variable {body : TxBody} {i n : Nat} {method : UInt32} {hash sig : List UInt8}

/-- The full input count, or one input under ANYONECANPAY. -/
def inputCount (body : TxBody) (method : UInt32) : Nat :=
  if anyoneCanPay method then 1 else body.inputs.val.length

/-- The version and the canonical count of effective inputs. -/
def inputPrefix (body : TxBody) (method : UInt32) : List UInt8 :=
  Codec.encode body.version ++ CompactSize.encode (UInt64.ofNat (inputCount body method))

/-- The selected count is exactly the length of the effective
input vector in the existing signing projection. -/
theorem inputCount_eq (valid : i < body.inputs.val.length) (code : Script) :
    inputCount body method =
      (LegacySigning.modified body i code method).inputs.val.length := by
  unfold inputCount LegacySigning.modified
  dsimp only
  split
  · rename_i one
    rw [LegacyInputs.signing_single one valid]
    rfl
  rename_i all
  simp only [LegacyInputs.signing, all, Bool.false_eq_true, ↓reduceIte,
    LegacyInputs.patched_eq, List.length_mapIdx]

/-- The initial cursor of the transaction serializer describes
precisely the two fields before the first signed input. -/
theorem inputPrefix_eq (valid : i < body.inputs.val.length) (code : Script) :
    inputPrefix body method =
      SerializerInputs.bytes (LegacySigning.modified body i code method) 0 := by
  rw [SerializerInputs.start, inputPrefix, inputCount_eq valid code]
  rfl

/-- The initial stream's bytes are the corresponding leading
bytes of the independent legacy signing preimage for any script. -/
theorem inputPrefix_take (valid : i < body.inputs.val.length) (code : List UInt8) :
    (legacyPreimage code body i method).take (inputPrefix body method).length =
      inputPrefix body method := by
  have len : (inputCommitments body).length = body.inputs.val.length := by
    simp [inputCommitments]
  have active : i < (inputCommitments body).length := by rwa [len]
  unfold legacyPreimage legacyInputs inputPrefix inputCount
  dsimp only
  by_cases one : anyoneCanPay method
  · simp only [one, ↓reduceIte, List.getElem?_eq_getElem active, List.append_assoc]
    rw [← List.append_assoc]
    exact List.take_left
  simp only [one, Bool.false_eq_true, ↓reduceIte, len, List.append_assoc]
  rw [← List.append_assoc]
  exact List.take_left

/-- Method one takes the entire input vector, even when the
selected input has no corresponding output. -/
theorem inputPrefix_all (body : TxBody) :
    inputPrefix body 1 = Codec.encode body.version ++
      CompactSize.encode (UInt64.ofNat body.inputs.val.length) := rfl

/-- The initial signing prefix is bounded independently of the
transaction, even when the count needs a full 64-bit payload. -/
theorem inputPrefix_bound (body : TxBody) (method : UInt32) :
    (inputPrefix body method).length ≤ 13 := by
  rw [inputPrefix, List.length_append]
  exact Nat.add_le_add (show (Codec.encode body.version).length ≤ 4 from le_rfl)
    (CompactSize.encode_length_le _)

private theorem grows {n k : Nat} (body : TxBody) (le : n ≤ k)
    (fit : k ≤ body.inputs.val.length) :
    SerializerInputs.bytes body n <+: SerializerInputs.bytes body k := by
  induction le with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih =>
    rw [SerializerInputs.step fit]
    exact (ih (by omega)).trans (List.prefix_append _ _)

/-- After any number of records the serializer cursor still
describes the exact leading bytes of the ordinary P2PKH preimage. -/
theorem records_take (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20) (fit : n ≤ inputCount body method) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    (legacyPreimage (Spend.keyHashCode hash sig) body i method).take
      (SerializerInputs.bytes b n).length = SerializerInputs.bytes b n := by
  intro b
  rw [inputCount_eq valid (LegacyInputs.keyHashScript hash sig size)] at fit
  have same : Codec.encode b ++ Codec.encode method =
      legacyPreimage (Spend.keyHashCode hash sig) body i method :=
    LegacySigning.preimage valid regular (LegacyInputs.keyHash_encoded size)
  obtain ⟨rest, covered⟩ := grows b fit le_rfl
  rw [← same, ← SerializerInputs.complete b, ← covered]
  simp only [List.append_assoc]
  exact List.take_left

end BtcLean.Impl.ISA.Core.Legacy
