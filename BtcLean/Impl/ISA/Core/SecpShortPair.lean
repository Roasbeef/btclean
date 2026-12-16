import BtcLean.Impl.ISA.Core.SecpPair

/-!
  # Short-form DER fields and their compact representations

  Each INTEGER has an explicit number of leading zeros and a
  nonempty significant part of at most 32 bytes. The compact
  parser receives two right-aligned, zero-extended fields.
  This description includes sign padding and shorter integers.

  Checked claims:
  * Both compact fields occupy exactly 32 bytes.
  * The leading zeros in either representation preserve the value.
  * The independent parser returns the compact values or the zero pair.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- The integer content includes the leading zeros read by the parser. -/
def shortContent (a : List UInt8) (p : Nat) : List UInt8 := List.replicate p 0 ++ a

/-- The compact integer occupies the rightmost bytes of its 32-byte slot. -/
def compactField (a : List UInt8) : List UInt8 := shortContent a (32 - a.length)

/-- The sequence and both integers have one-byte lengths. -/
def shortBody (a b : List UInt8) (p q : Nat) : List UInt8 :=
  [48, UInt8.ofNat (4 + (p + a.length) + (q + b.length)), 2, UInt8.ofNat (p + a.length)] ++
    shortContent a p ++ [2, UInt8.ofNat (q + b.length)] ++ shortContent b q

/-- Both nonzero significant parts fit the compact slots. The
sequence, including the integer headers, fits a short-form length. -/
structure ShortPair (body a b : List UInt8) (p q : Nat) : Prop where
  /-- The significant part of the first integer fits its slot. -/
  left : 0 < a.length ∧ a.length ≤ 32
  /-- The significant part of the second integer fits its slot. -/
  right : 0 < b.length ∧ b.length ≤ 32
  /-- The first significant byte of the left field is nonzero. -/
  first : a.head? ≠ some 0
  /-- The first significant byte of the right field is nonzero. -/
  second : b.head? ≠ some 0
  /-- The short-form sequence length has a clear high bit. -/
  fit : 4 + (p + a.length) + (q + b.length) < 128
  /-- The measured payloads and headers exhaust the original DER body. -/
  bytes : body = shortBody a b p q

variable {body a b : List UInt8} {p q : Nat}

/-- Prepending any number of zeros leaves the big-endian value unchanged. -/
theorem shortContent_value (a : List UInt8) (p : Nat) :
    natOfBytes (shortContent a p) = natOfBytes a := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [shortContent, List.replicate_succ, List.cons_append, Der.natOfBytes_cons,
      UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add]
    exact ih

/-- A significant part of at most 32 bytes produces a 32-byte compact field. -/
theorem compactField_length (h : a.length ≤ 32) : (compactField a).length = 32 := by
  simp only [compactField, shortContent, List.length_append, List.length_replicate]
  omega

/-- The compact field contains the value of the original significant bytes. -/
theorem compactField_value (a : List UInt8) : natOfBytes (compactField a) = natOfBytes a :=
  shortContent_value _ _

/-- The input length includes the two sequence bytes, two integer
headers, all leading zeros and the two significant payloads. -/
theorem ShortPair.length (h : ShortPair body a b p q) :
    body.length = 6 + (p + a.length) + (q + b.length) := by
  rw [h.bytes]
  simp only [shortBody, shortContent, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- The compact request splits into the two right-aligned integers. -/
theorem ShortPair.split (h : ShortPair body a b p q) :
    (compactField a ++ compactField b).length = 64 ∧
      (compactField a ++ compactField b).take 32 = compactField a ∧
      (compactField a ++ compactField b).drop 32 = compactField b := by
  have left := compactField_length h.left.2
  refine ⟨by rw [List.length_append, left, compactField_length h.right.2], ?_⟩
  rw [← left, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

/-- The synthetic full-width body contains only the two compact fields. -/
def compactBody (a b : List UInt8) : List UInt8 :=
  [48, 68, 2, 32] ++ compactField a ++ [2, 32] ++ compactField b

/-- The two compact fields form a full-width pair for the common
normalization and signature verification proofs. -/
theorem ShortPair.compactPair (h : ShortPair body a b p q) :
    Pair32 (compactBody a b) (compactField a) (compactField b) :=
  ⟨compactField_length h.left.2, compactField_length h.right.2, rfl⟩

/-- A short-form length survives the one-byte conversion. -/
theorem shortByte {n : Nat} (h : n < 128) : (UInt8.ofNat n).toNat = n := by
  have bound : n < 256 := by omega
  simpa using Nat.mod_eq_of_lt bound

private theorem shortInteger (bytes tail : List UInt8) (size : bytes.length < 128) :
    Der.readInteger (2 :: UInt8.ofNat bytes.length :: (bytes ++ tail)) = some (bytes, tail) := by
  have small : (UInt8.ofNat bytes.length).toNat = bytes.length := by
    exact shortByte size
  simp only [Der.readInteger, Der.readIntegerLength, small, ite_true, ite_eq_left size]
  rw [ite_eq_left (by simp), List.take_left, List.drop_left]

private theorem parseShort (xs ys : List UInt8) (fit : 4 + xs.length + ys.length < 128) :
    Der.parseLax ([48, UInt8.ofNat (4 + xs.length + ys.length), 2, UInt8.ofNat xs.length] ++
      xs ++ [2, UInt8.ofNat ys.length] ++ ys) = some (Der.laxValues xs ys) := by
  have small : (UInt8.ofNat (4 + xs.length + ys.length)).toNat =
      4 + xs.length + ys.length := by
    exact shortByte fit
  have second : Der.readInteger (2 :: UInt8.ofNat ys.length :: ys) = some (ys, []) := by
    simpa using shortInteger ys [] (by omega)
  rw [List.append_assoc, List.append_assoc]
  simp only [List.cons_append, List.nil_append, Der.parseLax, Der.skipSequenceLength, small,
    ite_eq_left fit, ite_true, shortInteger xs _ (by omega), second]

/-- The independent parser assigns the same values to the original
short-form payloads and to their compact representations. -/
theorem ShortPair.parse (h : ShortPair body a b p q) :
    Der.parseLax body = some (Der.laxValues (compactField a) (compactField b)) := by
  have lp : (shortContent a p).length = p + a.length := by simp [shortContent]
  have lq : (shortContent b q).length = q + b.length := by simp [shortContent]
  have parsed := parseShort (shortContent a p) (shortContent b q) (by rw [lp, lq]; exact h.fit)
  rw [lp, lq] at parsed
  rw [h.bytes, shortBody, parsed]
  simp only [Der.laxValues, Der.laxScalar_eq, shortContent_value, compactField_value]

/-- In-range significant parts yield the exact two unsigned integers
read from the compact slots, regardless of leading zeros. -/
theorem ShortPair.scalars (h : ShortPair body a b p q)
    (ha : natOfBytes a < groupOrder) (hb : natOfBytes b < groupOrder) :
    Der.parseLax body = some (natOfBytes (compactField a), natOfBytes (compactField b)) := by
  rw [h.parse, Der.laxValues, Der.laxScalar_eq, Der.laxScalar_eq, compactField_value,
    compactField_value, ite_eq_left ha, ite_eq_left hb]

/-- If either significant part is out of range the lax parser returns
the zero pair, even when the other integer is in range. -/
theorem ShortPair.overflow (h : ShortPair body a b p q)
    (bad : ¬ (natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder)) :
    Der.parseLax body = some (0, 0) := by
  rw [h.parse, Der.laxValues, Der.laxScalar_eq, Der.laxScalar_eq, compactField_value,
    compactField_value]
  split_ifs <;> first | rfl | tauto

end BtcLean.Impl.ISA.Core.SecpParse
