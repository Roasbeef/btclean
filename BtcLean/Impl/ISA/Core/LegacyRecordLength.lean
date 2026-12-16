import BtcLean.Impl.ISA.Core.LegacyRecordPoint

/-!
  # The method-one P2PKH input byte count

  The four-byte sequence and 36-byte outpoint are unchanged in
  every record. The script length takes one byte for all inputs.
  Exactly one input has script data.

  Checked claims:
  * The prefix through any number of complete inputs has 41 bytes
    per input plus the version and input count. The selected script
    contributes its length exactly once, after its own record.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize Spend

variable {body : TxBody} {i j : Nat} {hash sig : List UInt8}

/-- A complete method-one signing prefix contains the count and version,
41 bytes per input and the selected script if that input has been written. -/
theorem records_length (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (fit : j ≤ body.inputs.val.length) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    (SerializerInputs.bytes b j).length =
      (inputPrefix body 1).length + 41 * j +
        (if i < j then (keyHashCode hash sig).length else 0) := by
  intro b
  induction j with
  | zero =>
    rw [show SerializerInputs.bytes b 0 = inputPrefix body 1 from (inputPrefix_eq valid _).symm]
    simp
  | succ j ih =>
    have active : j < body.inputs.val.length := fit
    let x := body.inputs.val[j]
    let script := if j == i then keyHashCode hash sig else []
    have width : (CompactSize.encode (UInt64.ofNat script.length)).length = 1 := by
      unfold script
      split
      · rw [keyHashCode_length size]
        split <;> rfl
      rfl
    have step : SerializerInputs.bytes b (j + 1) =
        SerializerInputs.bytes b j ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout ++
          CompactSize.encode (UInt64.ofNat script.length) ++ script ++ Codec.encode x.sequence :=
      recordPoint_step valid (LegacyInputs.keyHashScript hash sig size) active
    rw [step]
    simp only [List.length_append, width, x.prevout.txid.property, ih active.le,
      show (Codec.encode x.prevout.vout).length = 4 from rfl,
      show (Codec.encode x.sequence).length = 4 from rfl]
    simp only [script, beq_iff_eq]
    split_ifs <;> try simp only [List.length_nil]
    all_goals omega

end BtcLean.Impl.ISA.Core.Legacy
