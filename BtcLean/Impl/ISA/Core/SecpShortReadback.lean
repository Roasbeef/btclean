import BtcLean.Impl.ISA.Core.SecpShortPair
import BtcLean.Impl.ISA.Core.SecpReadback

/-!
  # Compact object replies for the original short-form signature

  The two copies write only the significant bytes. Their compact
  request is identical to a full-width request for the padded
  integers. The final verification proof must recover the original
  DER body, including its potentially different source lengths.

  Checked claims:
  * The original and compact encodings have the same lax parse.
  * The same measured responses give the verification bit on the original bytes.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body a b keyBytes compact normal digest : List UInt8}
  {point : Point} {p q x y r s status code : Nat}

/-- The original short-form body and the full-width encoding of
the two compact fields parse to the same scalar values. -/
theorem ShortPair.sameParse (h : ShortPair body a b p q) :
    Der.parseLax body = Der.parseLax (compactBody a b) :=
  h.parse.trans h.compactPair.parse.symm

/-- Lax ECDSA verification checks exactly the same public key,
scalars and digest when given the compact encoding of these fields. -/
theorem ShortPair.sameTest (h : ShortPair body a b p q) (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key body digest =
      Ecdsa.verifyEncoded false key (compactBody a b) digest := by
  simp only [Ecdsa.verifyEncoded, Bool.false_and, h.sameParse]

/-- The measured parser, compact, normalization and verification
responses determine the signature test on the original DER bytes. -/
theorem Faithful.composedShort (rep : Faithful encode sig)
    (pair : ShortPair body a b p q) (pub : KeyResult encode key 1 keyBytes)
    (parsed : CompactResult sig (compactField a ++ compactField b) 1 compact)
    (normalize : NormalizeResult sig x y compact status normal)
    (verified : VerifyResult encode sig point r s keyBytes normal digest code) :
    code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  rw [pair.sameTest]
  exact rep.composed pair.compactPair pub parsed normalize verified

end BtcLean.Impl.ISA.Core.SecpParse
