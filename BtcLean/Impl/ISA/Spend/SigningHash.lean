import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.ScriptTokens

/-!
  # The two results of calcSignatureHash

  The routine returns the double hash of the signed transaction, or the number
  one if SIGHASH_SINGLE has no output for the input.

  Checked claims:
  * The store of one byte in a zero buffer gives the fixed value.
  * The double hash of the signed transaction and the hash type is the legacy
    signature hash of the Script interpreter.
  * The fixed value is this hash in the exceptional case.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {m : Memory} {out : Word} {code : List UInt8} {body : TxBody} {index : Nat}
  {hashType : UInt32}

/-- The fixed value of the SIGHASH_SINGLE case in memory. -/
theorem one_stored (zero : ∀ i < 32, m (out + word i) = 0) :
    ShaReply.argument (storeLE 1 m out 1) out 32 = one.val := by
  have bytes : one.val = 1 :: List.replicate 31 0 := one_bytes
  rw [bytes]
  refine ShaReply.reads rfl (by decide) fun i hi => ?_
  have small : i < 32 := hi
  by_cases first : i = 0
  · subst first
    simp [storeLE, word]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [List.getElem_cons_succ, List.getElem_replicate]
  refine Eq.trans ?_ (zero _ small)
  unfold storeLE
  refine ite_eq_right ?_
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The hash of the exceptional case. -/
theorem one_hash (single : isSingle hashType = true) (few : body.outputs.val.length ≤ index) :
    legacyBody code body index hashType = one := by
  simp [legacyBody, legacyHashes, single, few]

/-- The preimage of the edited transaction gives the legacy signature hash. -/
theorem signed_hash (parses : Parses code) (bound : (removeCodeSeparators code).length < 2 ^ 64)
    (valid : index < body.inputs.val.length)
    (regular : ¬(isSingle hashType = true ∧ body.outputs.val.length ≤ index)) :
    digest (Codec.encode (LegacySigning.modified body index (strippedScript code bound)
      hashType) ++ Codec.encode hashType) = legacyBody code body index hashType := by
  rw [LegacySigning.preimage valid regular (parses.encode bound), ← parses.legacy, legacyBody]
  refine (ite_eq_left ?_).symm
  by_cases single : isSingle hashType = true
  · have : ¬body.outputs.val.length ≤ index := fun h => regular ⟨single, h⟩
    simp [legacyHashes, valid, single, this]
  simp [legacyHashes, valid, single]

end BtcLean.Impl.ISA.Spend.Signing
