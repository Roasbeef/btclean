import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Script.Spend.Checker

/-!
  # The reference ECDSA check by the form of its operands

  Checked claims:
  * A key without a known form verifies nothing.
  * A signature with a hash type byte is checked against the digest for
    that byte.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SigVersion SpendContext)

variable {ctx : SpendContext} {sig key code : List UInt8} {version : SigVersion}

/-- A key without a known form verifies nothing. -/
theorem checkEcdsa_shape (bad : ¬HasKeyShape key) :
    ctx.checkEcdsa sig key code version = false := by
  unfold SpendContext.checkEcdsa
  split
  · rfl
  · split
    · rfl
    · exact verifyEncoded_of_failed_parse (.inl (keyParses_of_bad_shape bad))

/-- The answer for a signature with a hash type byte. -/
theorem checkEcdsa_snoc {body : List UInt8} {last : UInt8} {digest : Hash256}
    (hash : ctx.ecdsaSighash code version last.toUInt32 = some digest) :
    ctx.checkEcdsa (body ++ [last]) key code version =
      Secp256k1.Ecdsa.verifyEncoded false key body digest.bytes := by
  simp [SpendContext.checkEcdsa, hash]

end BtcLean.Impl.ISA.Spend
