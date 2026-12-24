import BtcLean.Impl.ISA.Core.LegacyOutputProgress
import BtcLean.Impl.ISA.Spend.KeyHashTokens

/-!
  # The legacy preimage for any script code

  A legacy signature commits to a script code of at most 10,000 bytes. When
  the code parses to its end and no token is a separator, the ordinary
  transaction codec writes exactly the bytes of the preimage.

  Checked claims:
  * The separator filter changes neither the length nor the bytes.
  * The output loop, lock time and method complete the preimage.
  * Every written prefix stays far below the counters of the receiver.
-/

namespace BtcLean.Impl.ISA.Spend.LegacySigning

open BtcLean.Serialize BtcLean.Script BtcLean.Script.Sighash

variable {body : TxBody} {i n : Nat} {method : UInt32} {code : Script} {bytes : List UInt8}

/-- A traversal that meets no separator counts none. -/
theorem separatorCount (path : SeparatorFree bytes i) :
    countCodeSeparators (bytes.drop i) = 0 := by
  obtain ⟨steps⟩ := path
  induction steps with
  | done => simp [countCodeSeparators]
  | @next pos token suffix lt read skip _ ih =>
    have keep : bytes[pos] ≠ opCodeSeparator := by
      rw [← (Token.read_consumes read).1]
      exact skip
    rw [← (tokenCursor lt read).2.2] at ih
    rw [List.drop_eq_getElem_cons lt, countCodeSeparators]
    split
    · rfl
    rename_i _ _ good
    rw [read] at good
    cases good
    rw [ih, ite_eq_right (by simpa using keep)]

/-- The filtered script code has the ordinary counted encoding. -/
theorem code_encoded (path : SeparatorFree code.code.val 0) :
    serializeLegacyScriptCode code.code.val = Codec.encode code := by
  have count := separatorCount path
  have same := path.unchanged
  rw [List.drop_zero] at count same
  rw [serializeLegacyScriptCode, count, Nat.sub_zero, same]
  exact serializeScriptCode_eq_encode code

/-- The original lock time and complete method follow the effective outputs. -/
theorem code_complete (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (path : SeparatorFree code.code.val 0) :
    SerializerOutputs.bytes (modified body i code method)
        (Core.Legacy.outputCount body i method) ++ Codec.encode body.lockTime ++
      Codec.encode method = legacyPreimage code.code.val body i method := by
  rw [← preimage valid regular (code_encoded path),
    ← SerializerOutputs.complete (modified body i code method),
    Core.Legacy.outputCount_eq regular code]
  rfl

private theorem recordSize (x : TxIn) (small : x.scriptSig.code.val.length ≤ 10000) :
    (Codec.encode x).length ≤ 10049 := by
  have hash : x.prevout.txid.bytes.length = 32 := x.prevout.txid.2
  have index : (Codec.encode x.prevout.vout).length = 4 := encodeBitVecLE_length ..
  have seq : (Codec.encode x.sequence).length = 4 := encodeBitVecLE_length ..
  have count := CompactSize.encode_length_le (UInt64.ofNat x.scriptSig.code.val.length)
  rw [SerializerInputs.fields]
  simp only [List.length_append]
  omega

private theorem scripts (small : code.code.val.length ≤ 10000) :
    ∀ x ∈ (modified body i code method).inputs.val, x.scriptSig.code.val.length ≤ 10000 := by
  intro x mem
  have full : x ∈ (LegacyInputs.patched code i method body.inputs).val := by
    change x ∈ (LegacyInputs.signing code i method body.inputs).val at mem
    dsimp only [LegacyInputs.signing] at mem
    split at mem
    · exact List.mem_of_mem_drop (List.mem_of_mem_take mem)
    exact mem
  rw [LegacyInputs.patched_eq, List.mapIdx_eq_zipIdx_map] at full
  obtain ⟨p, _, eq⟩ := List.mem_map.mp full
  rw [← eq]
  unfold LegacyInputs.replace
  dsimp only
  split
  · exact small
  exact Nat.zero_le _

private theorem elements (xs : List TxIn)
    (small : ∀ x ∈ xs, x.scriptSig.code.val.length ≤ 10000) :
    (encodeElems xs).length ≤ 10049 * xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have here := recordSize x (small x (.head _))
    have rest := ih fun y hy => small y (.tail _ hy)
    rw [encodeElems, List.length_append, List.length_cons]
    omega

/-- Every input prefix with an admissible script code is below 512 MiB. -/
theorem input_bound (limits : TxLimits body) (small : code.code.val.length ≤ 10000) (n : Nat) :
    (SerializerInputs.bytes (modified body i code method) n).length ≤ 2 ^ 29 := by
  have total : (modified body i code method).inputs.val.length ≤ 2 ^ 15 := by
    dsimp only [modified, LegacyInputs.signing]
    split
    · exact (List.length_take_le _ _).trans (by decide)
    rw [LegacyInputs.patched_eq, List.length_mapIdx]
    exact limits.inputs
  have records := elements ((modified body i code method).inputs.val.take n)
    fun x hx => scripts small x (List.mem_of_mem_take hx)
  have len := List.length_take_le' n (modified body i code method).inputs.val
  have version : (Codec.encode (modified body i code method).version).length = 4 :=
    encodeBitVecLE_length ..
  have count := CompactSize.encode_length_le
    (UInt64.ofNat (modified body i code method).inputs.val.length)
  rw [SerializerInputs.bytes, List.length_append, List.length_append]
  omega

private theorem outputElements (xs : List TxOut) :
    (encodeElems xs).length ≤
      17 * xs.length + (xs.map fun x => x.scriptPubKey.code.val.length).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have size := SerializerOutputs.record x
    rw [encodeElems, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Every output prefix, including all counted inputs, is below one GiB. -/
theorem output_bound (limits : TxLimits body) (small : code.code.val.length ≤ 10000) (n : Nat) :
    (SerializerOutputs.bytes (modified body i code method) n).length ≤ 2 ^ 30 := by
  have eq : SerializerInputs.bytes (modified body i code method)
      (modified body i code method).inputs.val.length =
      Codec.encode (modified body i code method).version ++
        Codec.encode (modified body i code method).inputs := by
    rw [SerializerInputs.bytes, List.take_length, List.append_assoc]
    rfl
  have earlier := input_bound (i := i) (method := method) limits small
    (modified body i code method).inputs.val.length
  rw [eq] at earlier
  obtain ⟨outs, sum⟩ := SerializerOutputs.sizes limits i method
  have count := CompactSize.encode_length_le
    (UInt64.ofNat (modified body i code method).outputs.val.length)
  have len := (List.length_take_le' n (modified body i code method).outputs.val).trans outs
  have records := outputElements ((modified body i code method).outputs.val.take n)
  have part : (((modified body i code method).outputs.val.take n).map
      fun x => x.scriptPubKey.code.val.length).sum ≤ 2 ^ 20 := by
    refine le_trans ?_ sum
    have whole := congrArg (fun ys => (ys.map fun x : TxOut => x.scriptPubKey.code.val.length).sum)
      (List.take_append_drop n (modified body i code method).outputs.val)
    rw [List.map_append, List.sum_append] at whole
    exact whole ▸ Nat.le_add_right _ _
  rw [SerializerOutputs.bytes, List.length_append, List.length_append]
  omega

end BtcLean.Impl.ISA.Spend.LegacySigning
