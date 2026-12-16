import BtcLean.Impl.ISA.Core.LegacyInputModes

/-!
  # The measured input prefix in ordinary Core signing modes

  Each active input contributes 41 fixed bytes. The selected script
  appears exactly once, including in the one-input ANYONECANPAY case.

  Checked claims:
  * The prefix length tracks the active count and selected writer index.
  * Through any active outpoint, the stream agrees with the independent preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash Spend

variable {body : TxBody} {i j : Nat} {method : UInt32} {hash sig : List UInt8}

/-- At each completed record the signing prefix has 41 bytes per input
and exactly one script payload once its position has passed. -/
theorem record_length (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (fit : j ≤ inputCount body method) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    (SerializerInputs.bytes b j).length =
      (inputPrefix body method).length + 41 * j +
        (if selectedInput i method < j then (keyHashCode hash sig).length else 0) := by
  intro b
  induction j with
  | zero =>
    rw [show SerializerInputs.bytes b 0 = inputPrefix body method from
      (inputPrefix_eq valid _).symm]
    simp
  | succ j ih =>
    have active : j < inputCount body method := fit
    let x := body.inputs.val[inputSource i j method]'(inputSource_valid valid active)
    let script := if j == selectedInput i method then keyHashCode hash sig else []
    have width : (CompactSize.encode (UInt64.ofNat script.length)).length = 1 := by
      unfold script
      split
      · rw [keyHashCode_length size]
        split <;> rfl
      rfl
    have step : SerializerInputs.bytes b (j + 1) =
        SerializerInputs.bytes b j ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout ++
          CompactSize.encode (UInt64.ofNat script.length) ++ script ++
          Codec.encode (inputSequence i j method x) :=
      record_step valid (LegacyInputs.keyHashScript hash sig size) active
    rw [step]
    simp only [List.length_append, width, x.prevout.txid.property, ih active.le,
      show (Codec.encode x.prevout.vout).length = 4 from rfl,
      show (Codec.encode (inputSequence i j method x)).length = 4 from rfl]
    simp only [script, beq_iff_eq]
    split_ifs <;> try simp only [List.length_nil]
    all_goals omega

/-- An emitted outpoint uses the correct original source, including
when an isolated input comes from a nonzero transaction index. -/
theorem sourceOutpoint_take (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20) (active : j < inputCount body method) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    let x := body.inputs.val[inputSource i j method]'(inputSource_valid valid active)
    let chunk := SerializerInputs.bytes b j ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout
    (legacyPreimage (keyHashCode hash sig) body i method).take chunk.length = chunk := by
  intro b x chunk
  have next : SerializerInputs.bytes b (j + 1) <+:
      legacyPreimage (keyHashCode hash sig) body i method := by
    have eq := records_take (n := j + 1) (sig := sig) valid regular size active
    exact eq ▸ List.take_prefix _ _
  have part : chunk <+: SerializerInputs.bytes b (j + 1) := by
    unfold b
    rw [record_step valid _ active]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  obtain ⟨tail, eq⟩ := part.trans next
  rw [← eq]
  exact List.take_left

end BtcLean.Impl.ISA.Core.Legacy
