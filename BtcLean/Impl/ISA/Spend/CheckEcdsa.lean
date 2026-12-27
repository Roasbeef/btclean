import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Script.Spend.CheckContext

/-!
  # The reference ECDSA check by the form of its operands

  Checked claims:
  * A key without a known form verifies nothing.
  * A signature with a hash type byte is checked against the digest for
    that byte. The checker may find it in its signature cache.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SigVersion SpendContext CheckContext hasKeyLength)

variable {ctx : CheckContext} {sig key code : List UInt8} {version : SigVersion}

/-- The two readings of the first byte agree. -/
theorem hasKeyLength_iff : hasKeyLength key = true ↔ HasKeyShape key := by
  cases key with
  | nil => simp [hasKeyLength, HasKeyShape]
  | cons tag rest => rw [hasKeyLength, beq_iff_eq, HasKeyShape, List.length_cons, keySize]

/-- A key without a known form verifies nothing. -/
theorem checkEcdsa_shape (bad : ¬HasKeyShape key) :
    ctx.checkEcdsa sig key code version = false := by
  have length : hasKeyLength key = false := Bool.eq_false_iff.mpr (mt hasKeyLength_iff.mp bad)
  have own : ctx.toSpendContext.checkEcdsa sig key code version = false := by
    unfold SpendContext.checkEcdsa
    split
    · rfl
    · split
      · rfl
      · exact verifyEncoded_of_failed_parse (.inl (keyParses_of_bad_shape bad))
  rw [CheckContext.checkEcdsa, own, Bool.false_or, CheckContext.hitsEcdsa]
  split
  · rfl
  · split
    · rfl
    · rw [length, Bool.false_and]

/-- The answer for a signature with a hash type byte. -/
theorem checkEcdsa_snoc {body : List UInt8} {last : UInt8} {digest : Hash256}
    (shape : HasKeyShape key)
    (hash : ctx.ecdsaSighash code version last.toUInt32 = some digest) :
    ctx.checkEcdsa (body ++ [last]) key code version =
      (ctx.knowsEcdsa digest.bytes key body ||
        Secp256k1.Ecdsa.verifyEncoded false key body digest.bytes) := by
  simp [CheckContext.checkEcdsa, SpendContext.checkEcdsa, CheckContext.hitsEcdsa, hash,
    hasKeyLength_iff.mpr shape, Bool.or_comm]

end BtcLean.Impl.ISA.Spend
