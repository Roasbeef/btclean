import BtcLean.Impl.ISA.Core.SecpObjects

/-!
  # Reading the two parser objects back at ECDSA verification

  Normalization and verification receive memory objects. Their
  scalar and point witnesses need not be the ones supplied by the
  caller. The representation laws and the actual object bytes
  force the same result.

  Checked claims:
  * The successful compact parser used two in-range scalars.
  * Every matching chain of replies gives the independent ECDSA code.
  * Successful inputs have such a chain for any faithful representation.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body a b keyBytes compact normal digest : List UInt8}
  {p q : Point} {x y r s status code : Nat}

/-- A successful compact reply for these fields proves that both
unsigned integers are below the group order. -/
theorem Pair32.inRange (pair : Pair32 body a b) (h : CompactResult sig (a ++ b) 1 compact) :
    natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder := by
  by_contra bad
  have no := (pair.compact_overflow bad).1.mp h
  exact Nat.one_ne_zero no.1

/-- The parser objects read at the following calls force the final
integer to encode the independent check on the original key, DER body
and digest. The three services may pick different object witnesses. -/
theorem Faithful.composed (rep : Faithful encode sig)
    (pair : Pair32 body a b) (pub : KeyResult encode key 1 keyBytes)
    (parsed : CompactResult sig (a ++ b) 1 compact)
    (normalize : NormalizeResult sig x y compact status normal)
    (verified : VerifyResult encode sig q r s keyBytes normal digest code) :
    code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  cases pk : parseSec1 key with
  | none => exact (Nat.one_ne_zero (pub.zero_iff.mpr pk)).elim
  | some point =>
    obtain ⟨ha, hb⟩ := pair.inRange parsed
    have bytes := ((pair.compact ha hb).mp parsed).2
    rw [bytes] at normalize
    have canonical := normalizeResult sig ha hb
    have normalized := (rep.normalize normalize canonical).2
    have publicKey := ((Core.SecpParse.parsed pk).mp pub).2
    have size := verified.2.2.2.2.2.1
    rw [publicKey, normalized] at verified
    have actual := verifyResult encode sig pk ha canonical.low.2 size
    exact (rep.verify verified actual).trans (actual.agrees pk (pair.scalars ha hb))

/-- A parsed key and two in-range fields give a complete set of
admissible responses for every 32-byte digest. -/
theorem Faithful.responses (rep : Faithful encode sig)
    (pair : Pair32 body a b) (pk : parseSec1 key = some p)
    (ha : natOfBytes a < groupOrder) (hb : natOfBytes b < groupOrder)
    (size : digest.length = 32) :
    ∃ keyBytes compact normal status code,
      KeyResult encode key 1 keyBytes ∧ CompactResult sig (a ++ b) 1 compact ∧
      NormalizeResult sig (natOfBytes a) (natOfBytes b) compact status normal ∧
      VerifyResult encode sig p (natOfBytes a) (Ecdsa.normalizeS (natOfBytes b))
        keyBytes normal digest code ∧
      code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  have pub : KeyResult encode key 1 (encode p).toList := (parsed pk).mpr ⟨rfl, rfl⟩
  have ok : CompactResult sig (a ++ b) 1 (sig (natOfBytes a) (natOfBytes b)).toList :=
    (pair.compact ha hb).mpr ⟨rfl, rfl⟩
  have norm := normalizeResult sig ha hb
  have checked := verifyResult encode sig pk ha norm.low.2 size
  exact ⟨_, _, _, _, _, pub, ok, norm, checked, rep.composed pair pub ok norm checked⟩

end BtcLean.Impl.ISA.Core.SecpParse
