import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The order of byte strings

  `memcmp` orders two strings of the same size by their first different byte.
  This is the order of the numbers that the strings spell with the most
  significant byte first.

  Checked claims:
  * `rank_inj`: strings of the same size with the same number are equal.
  * `order_rank`: the sign of the result of `memcmp` is the order of the two
    numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The number that the bytes spell, the most significant byte first. -/
def rank : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat * 256 ^ xs.length + rank xs

variable {xs ys : List UInt8} {i n : Nat} {m : Memory} {a b v : Word}

/-- The number has at most as many digits as bytes. -/
theorem rank_lt_pow (xs : List UInt8) : rank xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have digit : x.toNat + 1 ≤ 256 := x.toNat_lt
    have := Nat.mul_le_mul_right (256 ^ xs.length) digit
    rw [rank, List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul] at this
    omega

/-- The first different byte decides. -/
theorem rank_lt (size : xs.length = ys.length) (lt : i < xs.length)
    (same : ∀ j < i, xs[j]? = ys[j]?) (less : xs[i] < ys[i]'(size ▸ lt)) : rank xs < rank ys := by
  induction xs generalizing ys i with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases ys with
    | nil => cases size
    | cons y ys =>
      have size : xs.length = ys.length := Nat.succ.inj size
      rw [rank, rank, size]
      cases i with
      | zero =>
        have less : x.toNat + 1 ≤ y.toNat := less
        have := Nat.mul_le_mul_right (256 ^ ys.length) less
        have small := rank_lt_pow xs
        rw [size] at small
        rw [Nat.add_mul] at this
        omega
      | succ i =>
        have head : x = y := by simpa using same 0 (Nat.succ_pos i)
        have := ih size (Nat.lt_of_succ_lt_succ lt)
          (fun j below => by simpa using same (j + 1) (by omega)) less
        rw [head]
        omega

/-- Strings of the same size with the same number are equal. -/
theorem rank_inj (size : xs.length = ys.length) (same : rank xs = rank ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => cases size
    | cons y ys =>
      have size : xs.length = ys.length := Nat.succ.inj size
      have one := rank_lt_pow xs
      have two := rank_lt_pow ys
      rw [rank, rank, size] at same
      rw [size] at one
      have pos : 0 < 256 ^ ys.length := Nat.pos_of_ne_zero (by simp)
      have head : x.toNat = y.toNat := by
        have left := congrArg (· / 256 ^ ys.length) same
        simpa [Nat.mul_comm _ (256 ^ ys.length), Nat.mul_add_div pos, Nat.div_eq_of_lt one,
          Nat.div_eq_of_lt two] using left
      rw [UInt8.toNat_inj.mp head] at same ⊢
      rw [ih size (by omega)]

/-- The sign of a comparison is the order of the numbers. -/
theorem order_rank (order : Order m a b n v) (one : Spells a xs m) (two : Spells b ys m)
    (left : xs.length = n) (right : ys.length = n) : v.toInt < 0 ↔ rank xs < rank ys := by
  obtain ⟨x, rfl, equal, first⟩ := order
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  by_cases all : ∀ i < n, m (a + word i) = m (b + word i)
  · have : xs = ys := List.ext_getElem (left.trans right.symm) fun i lt lt' => by
      have := all i (by omega)
      rw [one i lt, two i lt'] at this
      exact UInt8.toBitVec_inj.mp this
    rw [equal all, this]
    simp
  · classical
    have some : ∃ i, i < n ∧ m (a + word i) ≠ m (b + word i) := by
      by_contra none
      exact all fun i lt => by_contra fun ne => none ⟨i, lt, ne⟩
    obtain ⟨lt, ne⟩ := Nat.find_spec some
    have before (j : Nat) (less : j < Nat.find some) : m (a + word j) = m (b + word j) :=
      by_contra fun other => Nat.find_min some less ⟨by omega, other⟩
    generalize Nat.find some = i at lt ne before
    have result := (first i lt before ne).2
    rw [one i (by omega), two i (by omega)] at ne result
    have same (j : Nat) (less : j < i) : xs[j]? = ys[j]? := by
      have := before j less
      rw [one j (by omega), two j (by omega)] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        UInt8.toBitVec_inj.mp this]
    rw [result]
    constructor
    · exact fun less => rank_lt (left.trans right.symm) (by omega) same less
    · intro less
      by_contra not
      have other : ys[i] < xs[i] := by
        have ne : (xs[i]).toNat ≠ (ys[i]).toNat := fun eq =>
          ne (UInt8.toBitVec_inj.mpr (UInt8.toNat_inj.mp eq))
        exact Nat.lt_of_le_of_ne (Nat.not_lt.mp not) ne.symm
      have := rank_lt (right.trans left.symm) (by omega) (fun j less => (same j less).symm) other
      omega

end BtcLean.Impl.ISA.RV64.Chain
