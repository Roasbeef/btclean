import BtcLean.Impl.ISA.Core.SecpCompact

/-!
  # Core's normalization and ECDSA replies

  These contracts operate on parsed objects. The representation
  functions are shared with both parser contracts. The verifier
  reads the public key object, a normalized signature object and
  32 bytes at the digest pointer. It receives no Script verdict.

  Checked claims:
  * Normalization preserves the first scalar and produces a low second scalar.
  * Every valid request has a response with a determined return code.
  * Composing the calls recovers the independent encoded ECDSA test.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- Normalization reports whether it replaced the second scalar. -/
def normalizeCode (s : Nat) : Nat := if groupOrder / 2 < s then 1 else 0

/-- The normalization service consumes the given pair and writes the
representation of its normalized form, even for an in-place call. -/
def NormalizeResult (sig : Nat → Nat → Vector UInt8 64) (r s : Nat)
    (input : List UInt8) (code : Nat) (output : List UInt8) : Prop :=
  r < groupOrder ∧ s < groupOrder ∧ input = (sig r s).toList ∧
  code = normalizeCode s ∧ output = (sig r (Ecdsa.normalizeS s)).toList

/-- ECDSA operates on the parsed point, the normalized pair and
the unsigned big-endian value of the bytes presented to it. -/
def verifyCode (point : Point) (r s : Nat) (digest : List UInt8) : Nat :=
  if Ecdsa.verify point (natOfBytes digest) r s then 1 else 0

/-- The verification service checks a low-S pair. Both opaque objects
must be the ones representing the supplied mathematical operands. -/
def VerifyResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (point : Point) (r s : Nat) (keyBytes sigBytes digest : List UInt8) (code : Nat) : Prop :=
  (∃ key, parseSec1 key = some point) ∧ r < groupOrder ∧ s ≤ groupOrder / 2 ∧
  keyBytes = (encode point).toList ∧ sigBytes = (sig r s).toList ∧
  digest.length = 32 ∧ code = verifyCode point r s digest

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body input output keyBytes sigBytes digest : List UInt8}
  {point : Point} {r s code : Nat}

/-- An in-range pair admits the exact normalized object and code. -/
theorem normalizeResult (sig : Nat → Nat → Vector UInt8 64)
    (hr : r < groupOrder) (hs : s < groupOrder) :
    NormalizeResult sig r s (sig r s).toList (normalizeCode s)
      (sig r (Ecdsa.normalizeS s)).toList :=
  ⟨hr, hs, rfl, rfl, rfl⟩

/-- The normalized object represents the original first scalar and
a second scalar no higher than half the group order. -/
theorem NormalizeResult.low (h : NormalizeResult sig r s input code output) :
    output = (sig r (Ecdsa.normalizeS s)).toList ∧ Ecdsa.normalizeS s ≤ groupOrder / 2 :=
  ⟨h.2.2.2.2, Ecdsa.normalizeS_le h.2.1.le⟩

/-- A parsed key and a normalized pair provide an admissible verification
reply on every 32-byte message digest. -/
theorem verifyResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (parsed : parseSec1 key = some point) (hr : r < groupOrder) (low : s ≤ groupOrder / 2)
    (size : digest.length = 32) :
    VerifyResult encode sig point r s (encode point).toList (sig r s).toList digest
      (verifyCode point r s digest) :=
  ⟨⟨_, parsed⟩, hr, low, rfl, rfl, size, rfl⟩

/-- With the original parser results and a normalized second scalar,
the returned integer agrees with the independent lax ECDSA check. -/
theorem VerifyResult.agrees
    (h : VerifyResult encode sig point r (Ecdsa.normalizeS s) keyBytes sigBytes digest code)
    (parsed : parseSec1 key = some point) (pair : Der.parseLax body = some (r, s)) :
    code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  obtain ⟨_, _, _, _, _, size, result⟩ := h
  rw [result, verifyCode, Ecdsa.verifyEncoded_eq_verifyLowS, size, parsed, pair]
  rfl

end BtcLean.Impl.ISA.Core.SecpParse
