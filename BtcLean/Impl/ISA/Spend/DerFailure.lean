import BtcLean.Crypto.Secp256k1.Der

/-!
  # The selected btcd DERSIG branch

  The two linked checkers see the bytes before the signing method.
  Both distinguish a missing S tag from a missing S length. BIP66
  checks the combined length just after the tag position, so the
  second case needs a separate argument.

  Checked claims:
  * The fifteen malformed cases are exactly the failures of BIP66.
  * On a nonempty signature, success tests the strict DER prefix.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Secp256k1

/-- Each failure in the linked btcd checker selects its own error code. -/
inductive DerFailure where
  | tooShort | tooLong | sequenceTag | sequenceLength
  | missingSTag | missingSLength | totalLength
  | rTag | emptyR | negativeR | paddedR
  | sTag | emptyS | negativeS | paddedS
  deriving DecidableEq

namespace DerFailure

/-- The numeric txscript error stored in the local object before conversion. -/
def code : DerFailure → Nat
  | .tooShort => 32
  | .tooLong => 33
  | .sequenceTag => 34
  | .sequenceLength => 35
  | .missingSTag => 36
  | .missingSLength => 37
  | .totalLength => 38
  | .rTag => 39
  | .emptyR => 40
  | .negativeR => 41
  | .paddedR => 42
  | .sTag => 43
  | .emptyS => 44
  | .negativeS => 45
  | .paddedS => 46

/-- The byte at a position in the full signature, as in the literal BIP66 rule. -/
def value (sig : List UInt8) (j : Nat) : Nat :=
  (sig.getD j 0).toNat

/-- The first length octet counts the R content. -/
def lenR (sig : List UInt8) : Nat := value sig 3

/-- The S length octet follows the R content and S tag. -/
def lenS (sig : List UInt8) : Nat := value sig (5 + lenR sig)

/-- An unnecessary zero precedes an integer whose next byte has the sign bit clear. -/
abbrev padded (size first second : Nat) : Prop := 1 < size ∧ first = 0 ∧ second < 128

/-- The second integer must carry the INTEGER tag and a minimal nonnegative value. -/
def checkS (sig : List UInt8) : Option DerFailure :=
  if value sig (lenR sig + 4) ≠ 2 then some .sTag
  else if lenS sig = 0 then some .emptyS
  else if 128 ≤ value sig (lenR sig + 6) then some .negativeS
  else if padded (lenS sig) (value sig (lenR sig + 6)) (value sig (lenR sig + 7)) then
    some .paddedS
  else none

/-- The first integer has the same tag, sign and padding tests as the second. -/
def checkR (sig : List UInt8) : Option DerFailure :=
  if value sig 2 ≠ 2 then some .rTag
  else if lenR sig = 0 then some .emptyR
  else if 128 ≤ value sig 4 then some .negativeR
  else if padded (lenR sig) (value sig 4) (value sig 5) then some .paddedR
  else checkS sig

/-- The outer length must agree with both integer lengths before either value is read. -/
def contents (sig : List UInt8) : Option DerFailure :=
  if value sig 0 ≠ 48 then some .sequenceTag
  else if value sig 1 ≠ sig.length - 3 then some .sequenceLength
  else if lenR sig + 4 ≥ sig.length - 1 then some .missingSTag
  else if lenR sig + 5 ≥ sig.length - 1 then some .missingSLength
  else if lenR sig + lenS sig + 7 ≠ sig.length then some .totalLength
  else checkR sig

/-- The checker receives the body with the hash-type byte removed. -/
def classify (sig : List UInt8) : Option DerFailure :=
  if sig.length - 1 < 8 then some .tooShort
  else if 72 < sig.length - 1 then some .tooLong
  else contents sig

private theorem error_iff (p : Prop) [Decidable p] (fault : DerFailure)
    (rest : Option DerFailure) :
    (if p then some fault else rest) = none ↔ ¬p ∧ rest = none := by
  split <;> simp_all

private theorem pass_iff (p : Prop) [Decidable p] (rest : Bool) :
    (if p then false else rest) = true ↔ ¬p ∧ rest = true := by
  split <;> simp_all

/-- The two extra bounds branches preserve the literal BIP66 encoding decision. -/
theorem classify_none_iff (sig : List UInt8) :
    classify sig = none ↔ Der.isValidSignatureEncoding sig = true := by
  have size : sig.length - 1 < 8 ↔ sig.length < 9 := by omega
  have upper : 72 < sig.length - 1 ↔ sig.length > 73 := by omega
  have bound : lenR sig + 4 ≥ sig.length - 1 ↔ 5 + lenR sig ≥ sig.length := by omega
  simp only [classify, contents, checkR, checkS, error_iff, Der.isValidSignatureEncoding, pass_iff]
  simp only [size, upper, bound]
  simp only [ne_eq, not_not]
  by_cases last : lenR sig + 5 ≥ sig.length - 1
  · have bad : lenR sig + lenS sig + 7 ≠ sig.length := by omega
    unfold lenS lenR value at *
    simp only [last, bad, not_true_eq_false, false_and, and_false]
  simp only [last, not_false_eq_true, true_and]
  simp only [lenS, lenR, value, padded]

/-- Success on any nonempty token means its exact prefix is strict DER. -/
theorem classify_none_iff_strict {sig : List UInt8} (ne : sig ≠ []) :
    classify sig = none ↔ Der.isStrict sig.dropLast = true := by
  rw [classify_none_iff, ← Der.isValidSignatureEncoding_append_singleton
    sig.dropLast (sig.getLast ne), List.dropLast_append_getLast ne]

end DerFailure
end BtcLean.Impl.ISA.Spend
