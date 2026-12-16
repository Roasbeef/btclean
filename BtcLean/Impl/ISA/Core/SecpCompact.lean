import BtcLean.Impl.ISA.Core.SecpPair

/-!
  # Core's compact signature parser contract

  The input contains two big-endian scalars. A scalar may be
  zero. Overflow clears the object and returns zero. Otherwise
  the reply contains the representation of the two scalars. The
  representation stays explicit across parser and verifier calls.

  Checked claims:
  * Every 64-byte input has a reply with a 64-byte output.
  * For two short 32-byte DER fields the result uses those exact fields.
  * If either scalar overflows the output object is cleared.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- The compact parser returns one on two in-range scalars, zero
on overflow. The second half starts at byte 32. -/
def compactCode (input : List UInt8) : Nat :=
  if natOfBytes (input.take 32) < groupOrder ∧ natOfBytes (input.drop 32) < groupOrder
  then 1 else 0

/-- A successful parse installs the represented pair. A failed parse
leaves a cleared object. -/
def compactOutput (sig : Nat → Nat → Vector UInt8 64) (input : List UInt8) : List UInt8 :=
  if compactCode input = 1 then
    (sig (natOfBytes (input.take 32)) (natOfBytes (input.drop 32))).toList
  else zero

/-- The reply is a function of the full 64-byte parser input. -/
def CompactResult (sig : Nat → Nat → Vector UInt8 64) (input : List UInt8)
    (code : Nat) (output : List UInt8) : Prop :=
  input.length = 64 ∧ code = compactCode input ∧ output = compactOutput sig input

variable {sig : Nat → Nat → Vector UInt8 64} {der a b input output : List UInt8}
  {code : Nat}

/-- Every full input has a concrete reply of the required size. -/
theorem compactResult (sig : Nat → Nat → Vector UInt8 64) (h : input.length = 64) :
    CompactResult sig input (compactCode input) (compactOutput sig input) ∧
      (compactOutput sig input).length = 64 := by
  refine ⟨⟨h, rfl, rfl⟩, ?_⟩
  unfold compactOutput
  split <;> simp [zero]

/-- On a well-sized input the only possible reply consists of the
two indicated scalars when both are in range. -/
theorem Pair32.compact (pair : Pair32 der a b)
    (ha : natOfBytes a < groupOrder) (hb : natOfBytes b < groupOrder) :
    CompactResult sig (a ++ b) code output ↔
      code = 1 ∧ output = (sig (natOfBytes a) (natOfBytes b)).toList := by
  obtain ⟨size, left, right⟩ := pair.split
  simp [CompactResult, compactOutput, compactCode, size, left, right, ha, hb]

/-- The initialized zero request agrees with the general compact
parser under every representation mapping the zero pair to zero. -/
theorem compact_zero (cleared : (sig 0 0).toList = zero) :
    CompactResult sig zero 1 zero := by
  have lo : natOfBytes (zero.take 32) = 0 := by decide +kernel
  have hi : natOfBytes (zero.drop 32) = 0 := by decide +kernel
  have ok : 0 < groupOrder := by decide
  simp [CompactResult, compactOutput, compactCode, lo, hi, cleared, ok,
    show zero.length = 64 by rfl]

/-- An overflow in either field returns zero and clears the output
object, just as the independent parser produces the zero pair. -/
theorem Pair32.compact_overflow (pair : Pair32 der a b)
    (bad : ¬ (natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder)) :
    (CompactResult sig (a ++ b) code output ↔ code = 0 ∧ output = zero) ∧
      Der.parseLax der = some (0, 0) := by
  obtain ⟨size, left, right⟩ := pair.split
  refine ⟨?_, pair.overflow bad⟩
  simp only [CompactResult, size, compactOutput, compactCode, left, right, ite_eq_right bad,
    true_and, Nat.zero_ne_one, ↓reduceIte]

end BtcLean.Impl.ISA.Core.SecpParse
