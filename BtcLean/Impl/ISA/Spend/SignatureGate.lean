import BtcLean.Impl.ISA.Spend.KeyHashEncodingError

/-!
  # Empty signatures and empty DER bodies on the two-push path

  Script exempts an empty full signature from the encoding check.
  The represented pair of pushes always supplies at least one byte.
  A signature consisting only of a hash type has an empty DER body.

  Checked claims:
  * An empty full signature and a one-byte signature differ under DERSIG.
  * Every signature in this template goes through the nonempty rule.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1

/-- The encoding rule exempts the empty full signature, but a signature
containing just a hash type fails this rule exactly when DERSIG is enabled. -/
theorem keyHash_empty_encodings (flags : Flags) (method : UInt8) :
    checkSignatureEncoding flags [] = .ok () ∧
    checkSignatureEncoding flags [method] =
      if flags.derSig then .error .sigDer else .ok () := by
  constructor
  · simp [checkSignatureEncoding]
  rw [keyHash_encoding flags (by simp)]
  have empty : Der.isStrict [] = false := by decide +kernel
  simp [empty]

/-- Two complete represented pushes exclude an empty full signature.
Script therefore checks the prefix before the signature's hash-type byte. -/
theorem keyHash_push_encoding (flags : Flags) {sig : List UInt8} {signature key : Token}
    (seq : PushSequence sig [signature, key]) :
    signature.data ≠ [] ∧ checkSignatureEncoding flags signature.data =
      if flags.derSig && !Der.isStrict signature.data.dropLast then .error .sigDer
      else .ok () := by
  have pos := (seq.bounds signature (by simp)).1
  have nonempty : signature.data ≠ [] := by
    intro h
    simp [h] at pos
  exact ⟨nonempty, keyHash_encoding flags nonempty⟩

end BtcLean.Impl.ISA.Spend
