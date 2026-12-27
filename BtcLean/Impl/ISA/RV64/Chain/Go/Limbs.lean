import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # The words of a natural number of Go

  Checked claims:
  * The words are the same if their range is unchanged.
  * Only zero has no words.
  * An empty slice is zero, and a slice with one word has its value.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The `len` words at `d` are the number `v`. The highest one is not zero.
The slice has room for `cap` words. -/
structure Limbs (m : Memory) (d : Word) (len cap v : Nat) : Prop where
  /-- The words fit. -/
  fit : len ≤ cap
  /-- The number of bytes is a small number. -/
  small : cap < 2 ^ 32
  /-- The value. -/
  value : number m d (8 * len) = v
  /-- There are no leading zeros. -/
  high : len ≠ 0 → 2 ^ (64 * (len - 1)) ≤ v

variable {m heap : Memory} {d : Word} {len cap v : Nat}

/-- An unchanged range keeps the words. -/
theorem Limbs.same (h : Limbs m d len cap v) (same : Same (d, 8 * cap) m heap) :
    Limbs heap d len cap v where
  fit := h.fit
  small := h.small
  value := by
    have inner : Same (d, 8 * len) m heap := fun x hit =>
      same x (Part.head (by have := h.fit; omega) x hit)
    exact inner.number.trans h.value
  high := h.high

/-- An empty slice is zero. -/
theorem Limbs.nil (m : Memory) (d : Word) : Limbs m d 0 0 0 :=
  ⟨le_rfl, by decide, rfl, fun some => absurd rfl some⟩

/-- A slice with one word. -/
theorem Limbs.single (word : readLE m d 8 = BitVec.ofNat 64 v) (some : v ≠ 0)
    (small : v < 2 ^ 64) : Limbs m d 1 1 v where
  fit := le_rfl
  small := by decide
  value := by
    have := readLE_toNat m d (n := 8) le_rfl
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
    exact this.symm
  high _ := Nat.pos_of_ne_zero some

/-- Only zero has no words. -/
theorem Limbs.zero_iff (h : Limbs m d len cap v) : len = 0 ↔ v = 0 := by
  constructor
  · rintro rfl
    exact h.value.symm
  · intro zero
    by_contra ne
    have := h.high ne
    have := Nat.two_pow_pos (64 * (len - 1))
    omega

/-- The value is below the power that belongs to the length. -/
theorem Limbs.lt (h : Limbs m d len cap v) : v < 2 ^ (64 * len) := by
  have := number_lt m d (8 * len)
  rw [h.value] at this
  exact lt_of_lt_of_eq this (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega)

end BtcLean.Impl.ISA.RV64.Go
