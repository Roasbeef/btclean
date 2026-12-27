import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Big-endian numbers in memory

  The package `math/big` of Go reads the bytes of a number from the highest to
  the lowest. A hash has the opposite order.

  Checked claims:
  * The big-endian value of a reversed copy is the little-endian value of the
    source.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)

/-- The big-endian value of the `n` bytes at `a`. -/
def reversed (m : Memory) (a : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => reversed m a n * 256 + (m (a + BitVec.ofNat 64 n)).toNat

variable {m heap : Memory} {a b : Word} {n : Nat}

/-- An unchanged range gives the same big-endian number. -/
theorem Same.reversed (h : Same (a, n) m heap) : reversed heap a n = reversed m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Symbolic.reversed, Symbolic.reversed, h.byte (Nat.lt_succ_self n),
      ih fun x hit => h x (lt_trans hit (Nat.lt_succ_self n))]

/-- The bytes at `a` are those at `b` in the opposite order. -/
theorem reversed_eq (h : ∀ i < n, readLE heap (a + BitVec.ofNat 64 i) 1 =
    readLE m (b + BitVec.ofNat 64 (n - 1 - i)) 1) : reversed heap a n = number m b n := by
  have byte (i : Nat) (lt : i < n) : (heap (a + BitVec.ofNat 64 i)).toNat =
      (m (b + BitVec.ofNat 64 (n - 1 - i))).toNat := by
    have := congrArg BitVec.toNat (h i lt)
    rw [readLE_toNat _ _ (by decide), readLE_toNat _ _ (by decide)] at this
    simpa [number] using this
  suffices ∀ k ≤ n, reversed heap a k * 256 ^ (n - k) + number m b (n - k) = number m b n by
    simpa [number] using this n le_rfl
  intro k
  induction k with
  | zero => intro _; simp [reversed]
  | succ k ih =>
    intro le
    rw [← ih (by omega), show n - k = n - (k + 1) + 1 by omega, number, reversed, byte k (by omega),
      show n - 1 - k = n - (k + 1) by omega, pow_succ]
    ring

end BtcLean.Impl.ISA.Symbolic
