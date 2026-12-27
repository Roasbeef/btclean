import BtcLean.Impl.ISA.Reflect.Bits
import BtcLean.Impl.ISA.Reflect.Sum

/-!
  # Named intermediate words

  A hash function alternates sums with bitwise functions. Neither normal form
  covers the other, so a run names an intermediate word when it changes from
  one form to the other. The definition of a name uses only smaller names.

  Checked claims:
  * Definitions that compare equal are equal.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- The word that a name stands for. -/
inductive Definition where
  /-- A free word, such as a word of the message. -/
  | input
  /-- A packed sum of smaller names. -/
  | sum (n : Nat)
  /-- A bitwise function of smaller names. -/
  | bits (b : Bits)
  deriving Repr, Inhabited, Lean.ToExpr

namespace Definition

/-- A number for the search in a table. -/
def key : Definition → Nat
  | input => 0
  | sum n => 2 * (n % 0x1ffffffffffff6bb) + 1
  | bits b => 2 * b.key + 2

/-- Compare two definitions. -/
def beq : Definition → Definition → Bool
  | sum n, sum m => n.beq m
  | bits b, bits c => b.beq c
  | _, _ => false

/-- Definitions that compare equal are equal. -/
theorem eq_of_beq {a b : Definition} (h : beq a b = true) : a = b := by
  unfold beq at h
  split at h
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Bits.eq_of_beq h]
  · contradiction

/-- The definition of name `k` is not free and uses only smaller names. -/
def grounded (k : Nat) : Definition → Bool
  | input => false
  | sum n => Nat.blt n (1 <<< (64 * k))
  | bits b => b.within k

/-- The value of a definition. A free word has the given value. -/
def value (free : BitVec 32) (ρ : Nat → BitVec 32) : Definition → BitVec 32
  | input => free
  | sum n => sumValue ρ n
  | bits b => b.den ρ

/-- A grounded definition only depends on smaller names. -/
theorem value_congr {k : Nat} {ρ σ : Nat → BitVec 32} (same : ∀ i < k, ρ i = σ i)
    {d : Definition} (ok : d.grounded k = true) (x y : BitVec 32) : d.value x ρ = d.value y σ := by
  cases d with
  | input => contradiction
  | sum n => exact laneSum_congr (j := k) (by simpa using same) (Nat.blt_eq.mp ok)
  | bits b => exact Bits.den_congr same ok

end Definition

end BtcLean.Impl.ISA.Reflect
