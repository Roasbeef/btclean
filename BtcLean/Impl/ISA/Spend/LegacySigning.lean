import BtcLean.Impl.ISA.Spend.LegacyInputBytes
import BtcLean.Impl.ISA.Spend.LegacyOutputs

/-!
  # The transaction encoding for a legacy signature

  The copied body uses the usual transaction codec. The appended
  hash type is the complete four-byte word even when only a few of
  its bits selected the input and output projections.

  Checked claims:
  * The copied body and hash type give the independent signing preimage.
  * Its digest agrees with all nonexceptional legacy signing modes.
  * Both P2PKH script forms satisfy the script-encoding premise.
-/

namespace BtcLean.Impl.ISA.Spend.LegacySigning

open BtcLean.Script.Sighash BtcLean.Serialize

/-- The two projected vectors replace their original fields while
the transaction version and lock time are unchanged. -/
def modified (body : TxBody) (index : Nat) (code : Script) (hashType : UInt32) : TxBody :=
  { body with
    inputs := LegacyInputs.signing code index hashType body.inputs
    outputs := LegacyOutputs.signing index hashType body.outputs }

variable {index : Nat} {code : Script} {hashType : UInt32} {body : TxBody} {tx : Tx}
  {hash sig : List UInt8}

/-- Serializing the modified body and appending the hash type gives
the exact legacy preimage when the script is already separator-free. -/
theorem preimage (valid : index < body.inputs.val.length)
    (regular : ¬(isSingle hashType ∧ body.outputs.val.length ≤ index))
    (same : serializeLegacyScriptCode code.code.val = Codec.encode code) :
    Codec.encode (modified body index code hashType) ++ Codec.encode hashType =
      legacyPreimage code.code.val body index hashType := by
  change (Codec.encode body.version ++
    (Codec.encode (LegacyInputs.signing code index hashType body.inputs) ++
      (Codec.encode (LegacyOutputs.signing index hashType body.outputs) ++
        Codec.encode body.lockTime))) ++ Codec.encode hashType = _
  rw [LegacyInputs.encode_signing valid same, LegacyOutputs.encode_signing regular, legacyPreimage]
  simp only [List.append_assoc]

/-- The digest of those bytes is the legacy signature hash of the
original transaction at the selected input in every ordinary mode. -/
theorem digest (valid : index < tx.body.inputs.val.length)
    (regular : ¬(isSingle hashType ∧ tx.body.outputs.val.length ≤ index))
    (same : serializeLegacyScriptCode code.code.val = Codec.encode code) :
    Script.Sighash.digest (Codec.encode (modified tx.body index code hashType) ++
      Codec.encode hashType) = legacy code.code.val tx index hashType := by
  rw [preimage valid regular same, legacy_eq_digest _ _ valid
    (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]

/-- Both outcomes of P2PKH signature deletion give this digest without
an extra assumption on the contents of the hash push. -/
theorem keyHash_digest (size : hash.length = 20) (valid : index < tx.body.inputs.val.length)
    (regular : ¬(isSingle hashType ∧ tx.body.outputs.val.length ≤ index)) :
    Script.Sighash.digest
      (Codec.encode (modified tx.body index (LegacyInputs.keyHashScript hash sig size) hashType) ++
        Codec.encode hashType) = legacy (keyHashCode hash sig) tx index hashType :=
  digest valid regular (LegacyInputs.keyHash_encoded size)

end BtcLean.Impl.ISA.Spend.LegacySigning
