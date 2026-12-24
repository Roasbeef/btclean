import BtcLean.Crypto.Secp256k1.Schnorr

/-!
  # The parse checks of a BIP340 signature

  btcd parses the public key and the signature of a Taproot spend before it
  computes the signature hash, and it returns an error if either check fails.
  Script has one verdict for the whole signature. This module relates the two
  checks to that verdict.

  Checked claims:
  * A signature that verifies passes both checks, so an early error of btcd
    agrees with a failed verification.
-/

namespace BtcLean.Impl.ISA.Schnorr

open BtcLean.Secp256k1

/-- The checks of a public key: it has 32 bytes and lifts to a point. -/
def keyParses (key : List UInt8) : Bool :=
  key.length == 32 && (liftX (natOfBytes key)).isSome

/-- The checks of a signature: it has 64 bytes and both numbers are in
range. -/
def sigParses (sig : List UInt8) : Bool :=
  sig.length == 64 && decide (natOfBytes (sig.take 32) < fieldPrime) &&
    decide (natOfBytes (sig.drop 32) < groupOrder)

variable {key msg sig : List UInt8}

/-- A signature that verifies passes both checks. -/
theorem parses (h : Schnorr.verify key msg sig = true) :
    keyParses key = true ∧ sigParses sig = true := by
  unfold Schnorr.verify at h
  split_ifs at h with size
  cases lift : liftX (natOfBytes key) with
  | none => simp [lift] at h
  | some point =>
    simp only [lift] at h
    split_ifs at h with range
    exact ⟨by simp [keyParses, size.1, lift], by simp [sigParses, size.2, range.1, range.2]⟩

/-- If the public key does not parse, then no signature verifies. -/
theorem verify_of_key (h : keyParses key = false) : Schnorr.verify key msg sig = false :=
  Bool.eq_false_iff.mpr fun ok => by simp [(parses ok).1] at h

/-- A signature that does not parse does not verify. -/
theorem verify_of_sig (h : sigParses sig = false) : Schnorr.verify key msg sig = false :=
  Bool.eq_false_iff.mpr fun ok => by simp [(parses ok).2] at h

end BtcLean.Impl.ISA.Schnorr
