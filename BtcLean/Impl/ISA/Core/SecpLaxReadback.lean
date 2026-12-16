import BtcLean.Impl.ISA.Core.SecpLaxResult

/-!
  # Lax DER and the measured signature replies

  The compact parser, normalizer and ECDSA call use the same
  objects throughout. A failed parse needs no responses.

  Checked claims:
  * The service result agrees with the independent test on the original body.
  * A failed lax parse always rejects.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body a b keyBytes compact normal digest : List UInt8}
  {point : Point} {p q x y r s status code : Nat}

/-- The measured responses on the retained compact state determine
verification on the original lax encoding, with no scalar premise. -/
theorem Faithful.composedLax (rep : Faithful encode sig)
    (pair : LaxFields body a b p q) (pub : KeyResult encode key 1 keyBytes)
    (parsed : CompactResult sig
      (compactField (keptDigits a b) ++ compactField (keptDigits b a)) 1 compact)
    (normalize : NormalizeResult sig x y compact status normal)
    (verified : VerifyResult encode sig point r s keyBytes normal digest code) :
    code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  rw [pair.sameTest]
  exact rep.composed pair.compactPair pub parsed normalize verified

/-- An unsuccessful lax parse rules out an ECDSA success for every
key and digest, even when the key already parsed successfully. -/
theorem reject_of_lax_failure (bad : Der.parseLax body = none) (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key body digest = false := by
  unfold Ecdsa.verifyEncoded
  cases parseSec1 key <;> simp [bad]

end BtcLean.Impl.ISA.Core.SecpParse
