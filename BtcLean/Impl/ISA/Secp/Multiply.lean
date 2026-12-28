import BtcLean.Impl.ISA.Secp.Scalar
import BtcLean.Impl.ISA.Tape.Product

/-!
  # Checks for the functions that multiply

  Checked claims:
  * The check of a product gives the statement about the function.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 520

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- Words within bounds and more words within more bounds. -/
theorem Within.append {a b : List Word} {hs ks : List Nat} (ha : Within a hs) (hb : Within b ks) :
    Within (a ++ b) (hs ++ ks) := List.rel_append ha hb

theorem Within.of_length : ∀ {a : List Word} {n : Nat}, a.length = n →
    Within a (List.replicate n (2 ^ 64 - 1))
  | [], _, rfl => .nil
  | x :: _, _, rfl => .cons (Nat.le_sub_one_of_lt x.isLt) (Within.of_length rfl)

/-- Bounds of five words. -/
theorem Within.five {a b c d e : Word} {i j k l m : Nat}
    (h : Within [a, b, c, d, e] [i, j, k, l, m])
    (small : [i, j, k, l, m].all (Nat.blt · (2 ^ 64)) = true) :
    a ≤ BitVec.ofNat 64 i ∧ b ≤ BitVec.ofNat 64 j ∧ c ≤ BitVec.ofNat 64 k ∧
      d ≤ BitVec.ofNat 64 l ∧ e ≤ BitVec.ofNat 64 m := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq] at small
  obtain ⟨s1, s2, s3, s4, s5⟩ := small
  simp only [Within, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt s3, Nat.mod_eq_of_lt s4,
    Nat.mod_eq_of_lt s5]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Five words within bounds. -/
theorem Within.of_five {a b c d e : Word} {i j k l m : Nat} (h : a ≤ BitVec.ofNat 64 i ∧
    b ≤ BitVec.ofNat 64 j ∧ c ≤ BitVec.ofNat 64 k ∧ d ≤ BitVec.ofNat 64 l ∧
    e ≤ BitVec.ofNat 64 m) : Within [a, b, c, d, e] [i, j, k, l, m] := by
  have less {x : Word} {n : Nat} (h : x ≤ BitVec.ofNat 64 n) : x.toNat ≤ n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  exact .cons (less h.1) (.cons (less h.2.1) (.cons (less h.2.2.1) (.cons (less h.2.2.2.1)
    (.cons (less h.2.2.2.2) .nil))))

/-- Whole words are below a power of two. -/
theorem scalar_lt {xs : List Word} {n : Nat} (h : xs.length = n) : scalar xs < 2 ^ (64 * n) := by
  subst h
  induction xs with
  | nil => exact Nat.one_pos
  | cons x xs ih =>
    have := x.isLt
    rw [scalar, limbs, List.length_cons, Nat.mul_succ, Nat.pow_add]
    change limbs 64 xs < _ at ih
    omega

/-- The checked function multiplies two field elements. -/
theorem Multiplies.of_check {F : Calls} {e : Extract} {last : Nat}
    (h : e.multiplies [] (magnitude 8 ++ magnitude 8) (magnitude 1) 52 5 5 5 fieldPrime last =
      true) : Multiplies (e.eval F) := by
  intro a b ha hb
  have la : a.length = 5 := ha.length_eq
  have lb : b.length = 5 := hb.length_eq
  have five : e.outs.length = 5 := by
    simp only [Extract.multiplies, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1.1.2
  have := Extract.product (F := F) (args := a ++ b) (xs := a) (ys := b)
    (by rwa [la, lb]) (by simp) (Within.append ha hb)
    (fun i x at_ => by
      rw [List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.mp at_).1
        exact this)]
      exact at_)
    fun i x at_ => by
      rw [List.getElem?_append_right (by omega), show 5 + i - a.length = i by omega]
      exact at_
  rw [Extract.result, five] at this
  exact ⟨this.2, (Nat.modEq_iff_dvd.mpr (by exact_mod_cast this.1)).symm⟩

/-- The checked function squares a field element. -/
theorem Squares.of_check {F : Calls} {e : Extract} {last : Nat}
    (h : e.multiplies [] (magnitude 8) (magnitude 1) 52 5 0 5 fieldPrime last = true) :
    Squares (e.eval F) := by
  intro a ha
  have la : a.length = 5 := ha.length_eq
  have five : e.outs.length = 5 := by
    simp only [Extract.multiplies, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1.1.2
  have := Extract.product (F := F) (args := a) (xs := a) (ys := a)
    (by rwa [la]) (by simp) ha (fun _ _ at_ => at_) fun i x at_ => by rwa [Nat.zero_add]
  rw [Extract.result, five] at this
  exact ⟨this.2, (Nat.modEq_iff_dvd.mpr (by exact_mod_cast this.1)).symm⟩

/-- The checked function multiplies two numbers with 256 bits. -/
theorem MultipliesWide.of_check {F : Calls} {e : Extract} {last : Nat}
    (h : e.multiplies [] (List.replicate 8 (2 ^ 64 - 1)) (List.replicate 8 (2 ^ 64 - 1)) 64 4 4 4
      (2 ^ 512) last = true) : MultipliesWide (e.eval F) := by
  intro a b la lb
  have eight : e.outs.length = 8 := by
    simp only [Extract.multiplies, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1.1.2
  have := Extract.product (F := F) (args := a ++ b) (xs := a) (ys := b)
    (by rwa [la, lb]) (by simp) (Within.of_length (by rw [List.length_append, la, lb]))
    (fun i x at_ => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).choose]
      exact at_)
    fun i x at_ => by
      rw [List.getElem?_append_right (by omega), show 4 + i - a.length = i by omega]
      exact at_
  rw [Extract.result, eight] at this
  have small := scalar_lt (n := 8) this.2.length_eq
  have one := scalar_lt la
  have two := scalar_lt lb
  exact ((Nat.modEq_iff_dvd.mpr (by exact_mod_cast this.1)).symm).eq_of_lt_of_lt small
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' one two) (by decide))

end BtcLean.Impl.ISA.Secp
