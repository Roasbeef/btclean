import BtcLean.Crypto.Secp256k1.Ecdsa

/-!
  # The two legacy scriptcrypto parse responses

  Checked claims:
  * The key check accepts SEC1 keys only. The signature check uses
    the lax DER parser and requires two nonzero scalars below the order.
  * Failure of either check makes independent verification false,
    irrespective of the digest.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Secp256k1

/-- The result of parsing the incoming key in the legacy SEC1 formats. -/
def keyParses (bytes : List UInt8) : Bool :=
  (parseSec1 bytes).isSome

/-- The result of the scriptcrypto signature parser on the bytes after
removing the hash type. The lax parser permits trailing data and uses zero
for scalar overflow. The two range checks exclude zero as well. -/
def signatureParses (bytes : List UInt8) : Bool :=
  match Der.parseLax bytes with
  | none => false
  | some (r, s) => decide (0 < r ∧ r < groupOrder ∧ 0 < s ∧ s < groupOrder)

private theorem validScalars {r s : Nat} {p : Point} {z : Nat}
    (ok : Ecdsa.verifyLowS p z r s = true) :
    0 < r ∧ r < groupOrder ∧ 0 < s ∧ s < groupOrder := by
  unfold Ecdsa.verifyLowS Ecdsa.verify at ok
  split at ok
  · rename_i h
    obtain ⟨pos, lt, low, _⟩ := h
    refine ⟨pos, lt, ?_⟩
    unfold Ecdsa.normalizeS at low
    split at low <;> omega
  contradiction

/-- Either failed parse suffices to reject for every ECDSA digest. -/
theorem verifyEncoded_of_failed_parse {pub body digest : List UInt8}
    (failed : keyParses pub = false ∨ signatureParses body = false) :
    Ecdsa.verifyEncoded false pub body digest = false := by
  cases pk : parseSec1 pub with
  | none => simp [Ecdsa.verifyEncoded, pk]
  | some point =>
    cases der : Der.parseLax body with
    | none => simp [Ecdsa.verifyEncoded, pk, der]
    | some pair =>
      obtain ⟨r, s⟩ := pair
      simp only [keyParses, pk, Option.isSome_some, Bool.true_eq_false, false_or,
        signatureParses, der] at failed
      have bad : Ecdsa.verifyLowS point (natOfBytes digest) r s = false := by
        by_contra! yes
        have good := decide_eq_true (validScalars (Bool.eq_true_of_not_eq_false yes))
        rw [failed] at good
        contradiction
      simp [Ecdsa.verifyEncoded, pk, der, bad]

end BtcLean.Impl.ISA.Spend
