import Mathlib.Tactic.IntervalCases

/-!
  # Bitwise operations on numerals

  The operations on diagrams work on numerals. Each of them computes an
  operation that acts on every bit position alone.

  Checked claims:
  * Conjunction, disjunction and exclusive disjunction are such operations.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- Choose bits of `hi` where `x` has a one and bits of `lo` elsewhere. -/
def choose (x lo hi : BitVec 32) : BitVec 32 := x &&& hi ||| ~~~x &&& lo

/-- The choice between equal words is that word. -/
theorem choose_same (x a : BitVec 32) : choose x a a = a := by
  ext i hi
  simp [choose]
  cases x[i] <;> simp

/-- An operation on numerals that computes a bitwise operation on words. -/
structure Bitwise (f : Nat → Nat → Nat) (g : BitVec 32 → BitVec 32 → BitVec 32) : Prop where
  /-- The low 32 bits of the result are the operation on the low 32 bits. -/
  hom : ∀ a b, BitVec.ofNat 32 (f a b) = g (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
  /-- Each bit of the result depends only on the bits at the same position. -/
  choose : ∀ x a b c d, g (choose x a b) (choose x c d) = choose x (g a c) (g b d)

/-- Conjunction is bitwise. -/
theorem Bitwise.and : Bitwise Nat.land (· &&& ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

/-- Disjunction is bitwise. -/
theorem Bitwise.or : Bitwise Nat.lor (· ||| ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

/-- Exclusive disjunction is bitwise. -/
theorem Bitwise.xor : Bitwise Nat.xor (· ^^^ ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

end BtcLean.Impl.ISA.Reflect
