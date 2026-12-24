import BtcLean.Impl.ISA.WitnessScriptCode

/-!
  # The length of the BIP143 message

  Every field of the BIP143 message has a fixed length, apart from the script
  code. The digest of btcd counts the bytes in 64 bits, so a proof about it
  needs a bound for the message.

  Checked claims:
  * The message exceeds the script code by at most 200 bytes.
-/

namespace BtcLean.Impl.ISA.WitnessScriptCode

open BtcLean.Serialize BtcLean.Script.Sighash

private theorem zero_length : zeroHash.length = 32 := List.length_replicate

private theorem four (x : UInt32) : (Codec.encode x).length = 4 := rfl

private theorem eight (x : UInt64) : (Codec.encode x).length = 8 := rfl

private theorem prevout_length (x : OutPoint) : (Codec.encode x).length = 36 := by
  change (x.txid.val ++ Codec.encode x.vout).length = 36
  rw [List.length_append, x.txid.property, four]

private theorem prevouts_length (inputs : List (OutPoint × UInt32)) (hashType : UInt32) :
    (hashPrevouts inputs hashType).length = 32 := by
  unfold hashPrevouts
  split_ifs
  · exact zero_length
  exact Sha256.sha256d_length _

private theorem sequence_length (inputs : List (OutPoint × UInt32)) (hashType : UInt32) :
    (hashSequence inputs hashType).length = 32 := by
  unfold hashSequence
  split_ifs
  · exact zero_length
  exact Sha256.sha256d_length _

private theorem outputs_length (outputs : List TxOut) (index : Nat) (hashType : UInt32) :
    (hashOutputs outputs index hashType).length = 32 := by
  unfold hashOutputs
  split_ifs
  · split
    · exact Sha256.sha256d_length _
    exact zero_length
  · exact zero_length
  exact Sha256.sha256d_length _

/-- btcd adds at most 25 bytes to the script code. -/
theorem expand_length (raw : List UInt8) : (expand raw).length ≤ raw.length + 25 := by
  by_cases form : KeyHash raw
  · have size : (raw.drop 2).length = 20 := by rw [List.length_drop, form.1]
    have push : Script.pushEncoding (raw.drop 2) = 0x14 :: raw.drop 2 := by
      simp [Script.pushEncoding, size]
    have whole : (expand raw).length = 25 := by
      rw [expand, ite_eq_left form, Script.payToWitnessKeyHashScript, push]
      simp [size]
    omega
  rw [expand, ite_eq_right form]
  omega

/-- The message is at most 200 bytes longer than the script code. -/
theorem preimage_length (code : List UInt8) (amount : UInt64) (body : TxBody) (index : Nat)
    (hashType : UInt32) :
    (witnessV0Preimage code amount body index hashType).length ≤ code.length + 200 := by
  cases h : body.inputs.val[index]? with
  | none => simp [witnessV0Preimage, inputCommitments_getElem?, h]
  | some input =>
    have nine := CompactSize.encode_length_le (UInt64.ofNat code.length)
    rw [witnessV0Preimage_eq _ _ _ _ h]
    simp only [List.length_append, four, eight, prevouts_length, sequence_length, outputs_length,
      prevout_length, serializeScriptCode]
    omega

end BtcLean.Impl.ISA.WitnessScriptCode
