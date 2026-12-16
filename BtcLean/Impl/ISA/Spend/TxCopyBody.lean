import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.TxCopySigning
import BtcLean.Impl.ISA.Spend.TxCopyOutputSigning

/-!
  # The installed legacy signing transaction

  The copied transaction holds a four-byte version and lock time.
  Their adjacent padding need not be initialized. The codec reads
  the measured slices, including an empty output vector for NONE.

  Checked claims:
  * Reading the edited body gives the independent legacy projection.
  * Encoding that body and the full saved method gives the legacy
    preimage and its digest for either key-hash script form.
  * These are statements about the codec applied to the measured
    bytes. The caller must establish those bytes and its own execution.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {m : Memory} {body : TxBody} {tx : Tx} {i : Nat} {ptr base slot : Word}
  {code : Script} {method : UInt32} {hash sig : List UInt8}

private theorem lowWord (h : Memory) (x : Word) :
    (readLE h x 8).truncate 32 = (readLE h x 4).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The endpoint words and the two edited slices read back the
legacy signing transaction, independent of padding or spare capacity. -/
theorem body_signing
    (version : (readLE m base 4).truncate 32 = body.version.toBitVec)
    (lock : (readLE m (base + 56) 4).truncate 32 = body.lockTime.toBitVec)
    (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (inputs : InputPass m body i ptr code.code.val.length body.inputs.val.length
      (sequenceCount method body.inputs.val.length))
    (outputs : OutputPass m body (blankCount i method))
    (inputSlice : SigningSlice m (base + 8) i body.inputs.val.length method)
    (outputSlice : OutputSlice m (base + 32) i body.outputs.val.length method)
    (program : ∀ k (hk : k < code.code.val.length), m (ptr + word k) = code.code.val[k].toBitVec)
    (outputBytes : ∀ j (hj : j < body.outputs.val.length)
      k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec) :
    TxRead.body m base = LegacySigning.modified body i code method := by
  rw [TxRead.body, lowWord, version, lowWord, lock, inputs.signing valid inputSlice program,
    outputs.signing regular outputSlice outputBytes]
  rfl

/-- The independently encoded transaction and measured method word
give the exact preimage for both lengths of the processed key-hash script. -/
theorem body_preimage (size : hash.length = 20) (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (actual : (readLE m slot 4).truncate 32 = method.toBitVec)
    (fields : TxRead.body m base =
      LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method) :
    Codec.encode (TxRead.body m base) ++ Codec.encode (UInt32.ofBitVec
      ((readLE m slot 4).truncate 32)) = legacyPreimage (keyHashCode hash sig) body i method := by
  rw [fields, actual]
  exact LegacySigning.preimage valid regular (LegacyInputs.keyHash_encoded size)

/-- The Lean digest of these measured fields agrees with legacy signing
at the original index, for every method outside the SINGLE exception. -/
theorem body_digest (size : hash.length = 20) (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle method ∧ tx.body.outputs.val.length ≤ i))
    (actual : (readLE m slot 4).truncate 32 = method.toBitVec)
    (fields : TxRead.body m base =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash sig size) method) :
    Script.Sighash.digest (Codec.encode (TxRead.body m base) ++ Codec.encode
      (UInt32.ofBitVec ((readLE m slot 4).truncate 32))) =
      legacy (keyHashCode hash sig) tx i method := by
  rw [body_preimage size valid regular actual fields,
    legacy_eq_digest _ _ valid (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]

end BtcLean.Impl.ISA.Spend.TxCopy
