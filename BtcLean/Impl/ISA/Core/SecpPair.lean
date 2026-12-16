import BtcLean.Impl.ISA.Core.SecpParse

/-!
  # Two 32-byte scalars in the lax signature parser

  The signed example uses a 70-byte signature prefix. The parser
  obtains each scalar from a 32-byte field with a one-byte length.
  The compact parser receives their concatenation in the same order.

  Checked claims:
  * The independent parser reads both fields without trailing bytes.
  * The compact input splits at 32 and has the same scalar values.
  * An overflow in either field yields the independent zero pair.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- The DER input contains precisely two short-form 32-byte integers. -/
def Pair32 (der a b : List UInt8) : Prop :=
  a.length = 32 ∧ b.length = 32 ∧ der = [0x30, 68, 2, 32] ++ a ++ [2, 32] ++ b

variable {der a b : List UInt8}

private theorem integer32 (ha : a.length = 32) (tail : List UInt8) :
    Der.readInteger (2 :: 32 :: (a ++ tail)) = some (a, tail) := by
  change (if 32 ≤ (a ++ tail).length then
    some ((a ++ tail).take 32, (a ++ tail).drop 32) else none) = _
  rw [ite_eq_left (by simp [ha]), ← ha, List.take_left, List.drop_left]

/-- Parsing this input gives exactly the independent scalar pair
for the two 32-byte fields. -/
theorem Pair32.parse (h : Pair32 der a b) :
    Der.parseLax der = some (Der.laxValues a b) := by
  obtain ⟨ha, hb, rfl⟩ := h
  have last : Der.readInteger (2 :: 32 :: b) = some (b, []) := by
    simpa using integer32 hb []
  rw [List.append_assoc, List.append_assoc]
  change (match Der.readInteger (2 :: 32 :: (a ++ 2 :: 32 :: b)) with
    | none => none
    | some (x, tail) =>
      match Der.readInteger tail with
      | none => none
      | some (y, _) => some (Der.laxValues x y)) = _
  rw [integer32 ha]
  simp only [last]

/-- The 64-byte compact request separates into the two original fields. -/
theorem Pair32.split (h : Pair32 der a b) :
    (a ++ b).length = 64 ∧ (a ++ b).take 32 = a ∧ (a ++ b).drop 32 = b := by
  refine ⟨by simp [h.1, h.2.1], ?_⟩
  rw [← h.1, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

/-- In-range fields produce their two big-endian integers. -/
theorem Pair32.scalars (h : Pair32 der a b)
    (ha : natOfBytes a < groupOrder) (hb : natOfBytes b < groupOrder) :
    Der.parseLax der = some (natOfBytes a, natOfBytes b) := by
  rw [h.parse, Der.laxValues, Der.laxScalar_eq, Der.laxScalar_eq, ite_eq_left ha, ite_eq_left hb]

/-- If either scalar overflows, the lax parser returns the zero pair. -/
theorem Pair32.overflow (h : Pair32 der a b)
    (bad : ¬ (natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder)) :
    Der.parseLax der = some (0, 0) := by
  rw [h.parse, Der.laxValues, Der.laxScalar_eq, Der.laxScalar_eq]
  split_ifs <;> first | rfl | tauto

end BtcLean.Impl.ISA.Core.SecpParse
