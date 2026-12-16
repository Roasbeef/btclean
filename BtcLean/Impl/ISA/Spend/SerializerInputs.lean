import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # The input prefix of the transaction serialization

  The prefix always includes the count of the entire effective vector.
  Each subsequent step selects a record by position in that vector.

  Checked claims:
  * The prefix starts with the version and input count.
  * Each step appends the previous hash, index, counted script and sequence.
  * The complete prefix followed by the remaining fields encodes the body.
  * The signing projection bounds both the script and the entire input prefix.
-/

namespace BtcLean.Impl.ISA.Spend.SerializerInputs

open BtcLean.Serialize BtcLean.Script.Sighash

variable {body : TxBody} {n i : Nat} {method : UInt32} {hash sig : List UInt8}

/-- The version, total input count and first n records of the serialized body. -/
def bytes (body : TxBody) (n : Nat) : List UInt8 :=
  Codec.encode body.version ++ CompactSize.encode (UInt64.ofNat body.inputs.val.length) ++
    encodeElems (body.inputs.val.take n)

/-- Before the first input, the stream contains just the version and count. -/
theorem start (body : TxBody) :
    bytes body 0 = Codec.encode body.version ++
      CompactSize.encode (UInt64.ofNat body.inputs.val.length) := by
  rw [bytes, List.take_zero, encodeElems, List.append_nil]

private theorem append (xs : List TxIn) (x : TxIn) :
    encodeElems (xs ++ [x]) = encodeElems xs ++ Codec.encode x := by
  induction xs with
  | nil => simp only [List.nil_append, encodeElems, List.append_nil]
  | cons a xs ih => rw [List.cons_append, encodeElems, ih, encodeElems, List.append_assoc]

/-- At an active position the next prefix appends that exact record. -/
theorem step (active : n < body.inputs.val.length) :
    bytes body (n + 1) = bytes body n ++ Codec.encode body.inputs.val[n] := by
  rw [bytes, List.take_succ_eq_append_getElem active, append, bytes, List.append_assoc
    (Codec.encode body.version ++ _) (encodeElems _)]

/-- The five writer payloads encode one input in transaction order. -/
theorem fields (x : TxIn) :
    Codec.encode x = x.prevout.txid.bytes ++ Codec.encode x.prevout.vout ++
      CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length) ++ x.scriptSig.code.val ++
      Codec.encode x.sequence := by
  change (x.prevout.txid.bytes ++ Codec.encode x.prevout.vout) ++
    (encodeCountedList x.scriptSig.code ++ Codec.encode x.sequence) = _
  rw [encodeCountedList, Packed.encodeElems_uint8]
  simp only [List.append_assoc]

/-- The input loop finishes immediately before the counted outputs and lock time. -/
theorem complete (body : TxBody) :
    bytes body body.inputs.val.length ++ Codec.encode body.outputs ++ Codec.encode body.lockTime =
      Codec.encode body := by
  change _ = Codec.encode body.version ++
    (encodeCountedList body.inputs ++ (Codec.encode body.outputs ++ Codec.encode body.lockTime))
  rw [bytes, List.take_length, encodeCountedList]
  simp only [List.append_assoc]

/-- No effective input contains more than the original 25-byte locking program,
even after an arbitrary ANYONECANPAY selection. -/
theorem script (size : hash.length = 20)
    (active : n < (LegacySigning.modified body i
      (LegacyInputs.keyHashScript hash sig size) method).inputs.val.length) :
    ((LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size)
      method).inputs.val[n].scriptSig.code.val.length) ≤ 25 := by
  let code := LegacyInputs.keyHashScript hash sig size
  have len : code.code.val.length ≤ 25 := by
    change (keyHashCode hash sig).length ≤ 25
    rw [keyHashCode_length size]
    split <;> decide
  let full := LegacyInputs.patched code i method body.inputs
  have mem : (LegacySigning.modified body i code method).inputs.val[n] ∈ full.val := by
    have pos := List.getElem_mem active
    change _ ∈ (LegacyInputs.signing code i method body.inputs).val at pos
    dsimp only [LegacyInputs.signing] at pos
    split at pos
    · exact List.mem_of_mem_drop (List.mem_of_mem_take pos)
    exact pos
  change (LegacySigning.modified body i code method).inputs.val[n].scriptSig.code.val.length ≤ 25
  generalize (LegacySigning.modified body i code method).inputs.val[n] = x at mem ⊢
  unfold full at mem
  rw [LegacyInputs.patched_eq, List.mapIdx_eq_zipIdx_map] at mem
  obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  unfold LegacyInputs.replace
  dsimp only
  split
  · exact len
  exact Nat.zero_le _

/-- Each effective record fits in 74 bytes, including its count and script. -/
theorem record (x : TxIn) (small : x.scriptSig.code.val.length ≤ 25) :
    (Codec.encode x).length ≤ 74 := by
  have hash : x.prevout.txid.bytes.length = 32 := x.prevout.txid.2
  have index : (Codec.encode x.prevout.vout).length = 4 :=
    encodeBitVecLE_length 4 x.prevout.vout.toBitVec
  have seq : (Codec.encode x.sequence).length = 4 := encodeBitVecLE_length 4 x.sequence.toBitVec
  have count := CompactSize.encode_length_le (UInt64.ofNat x.scriptSig.code.val.length)
  rw [fields]
  simp only [List.length_append]
  omega

private theorem lengthBound (small : ∀ j (lt : j < body.inputs.val.length),
    body.inputs.val[j].scriptSig.code.val.length ≤ 25)
    (n : Nat) (le : n ≤ body.inputs.val.length) :
    (bytes body n).length ≤ 13 + 74 * n := by
  induction n with
  | zero =>
    rw [start, List.length_append]
    have ver : (Codec.encode body.version).length = 4 :=
      encodeBitVecLE_length 4 body.version.toBitVec
    have count := CompactSize.encode_length_le (UInt64.ofNat body.inputs.val.length)
    omega
  | succ n ih =>
    have lt : n < body.inputs.val.length := le
    rw [step lt, List.length_append]
    have size := record body.inputs.val[n] (small n lt)
    have prev := ih lt.le
    omega

/-- At every cursor the input prefix is bounded by four MiB, including
the version, the full input count, and all fields of processed inputs. -/
theorem bound (limits : TxLimits body) (size : hash.length = 20) (n : Nat) :
    (bytes (LegacySigning.modified body i
      (LegacyInputs.keyHashScript hash sig size) method) n).length ≤ 2 ^ 22 := by
  let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
  have total : b.inputs.val.length ≤ 2 ^ 15 := by
    dsimp only [b, LegacySigning.modified, LegacyInputs.signing]
    split
    · exact (List.length_take_le _ _).trans (by decide)
    rw [LegacyInputs.patched_eq, List.length_mapIdx]
    exact limits.inputs
  have lim := lengthBound (body := b) (fun _ => script size)
    (min n b.inputs.val.length) (Nat.min_le_right _ _)
  have same : bytes b (min n b.inputs.val.length) = bytes b n := by
    rw [bytes, bytes, ← List.take_take, List.take_length]
  rw [same] at lim
  change (bytes b n).length ≤ 2 ^ 22
  omega

end BtcLean.Impl.ISA.Spend.SerializerInputs
