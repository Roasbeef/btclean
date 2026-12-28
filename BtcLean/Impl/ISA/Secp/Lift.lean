import BtcLean.Crypto.Secp256k1.PowMod
import BtcLean.Crypto.Secp256k1.PubKey
import BtcLean.Crypto.Secp256k1.Weierstrass
import BtcLean.Impl.ISA.Secp.Field
import BtcLean.Impl.ISA.Secp.Group
import BtcLean.Impl.ISA.Secp.Program

/-!
  # What lifting an x coordinate computes

  libsecp256k1 takes `(x^3 + 7)^((p + 1) / 4)`, tests its square and negates it if the parity
  is wrong. This is `liftXWithParity`.

  Checked claims:
  - the point from such a root is the point that `liftXWithParity` returns;
  - without such a root `liftXWithParity` returns no point.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1

/-- The root that the code takes for the point with coordinate `x`. -/
def liftRoot (x : Fp) : Fp := (x ^ 3 + 7) ^ ((fieldPrime + 1) / 4)

/-- The function lifts an x coordinate to the point with the given parity of `y`. The first five
words are the coordinate and the next word is 1 for an odd `y`. The first eleven result words are
the point and the last one is 1 if there is a point. -/
def LiftsX (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 1 ++ [1]) →
    match liftXWithParity (element (a.take 5) % fieldPrime) (a.getD 5 0 == 1) with
    | some P => f a 11 = 1 ∧ IsGe (row f 11 a) P.toMathlib
    | none => f a 11 = 0

/-- A function that takes a square root keeps these bounds. -/
theorem TakesRoot.kept {F : Calls} (root : TakesRoot (F 9)) :
    (⟨9, magnitude 8, magnitude 1 ++ [1]⟩ : Promise).Kept F := by
  intro xs fit j h at_
  obtain ⟨bound, -, flag⟩ := root xs fit
  change (F 9 xs j).toNat ≤ h
  rcases Nat.lt_or_ge j 5 with small | big
  · exact of_row bound ((List.getElem?_append_left (l₂ := [1]) small).symm.trans at_)
  · rw [List.getElem?_append_right (show (magnitude 1).length ≤ j from big)] at at_
    obtain ⟨last, at_⟩ := List.getElem?_eq_some_iff.mp at_
    have : j = 5 := by
      have : (magnitude 1).length = 5 := rfl
      simp only [List.length_singleton] at last
      omega
    subst this
    obtain rfl : 1 = h := at_
    rw [flag]
    split <;> decide

/-- Words within bounds are within greater bounds. -/
theorem within_le : ∀ {xs : List Word} {hs ks : List Nat}, Within xs hs →
    List.Forall₂ (· ≤ ·) hs ks → Within xs ks
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons a h, .cons b k => .cons (a.trans b) (within_le h k)

/-- What the square root of `x^3 + 7` gives, stated with `liftRoot`. -/
theorem TakesRoot.lifts {f : Result} (root : TakesRoot f) {c : List Word} {x : Fp}
    (within : Within c (magnitude 8)) (cube : (element c : Fp) = x ^ 3 + 7) :
    (element (Secp.row f 5 c) : Fp) = liftRoot x ∧
      f c 5 = if liftRoot x ^ 2 = x ^ 3 + 7 then 1 else 0 := by
  obtain ⟨-, value, answer⟩ := root c within
  unfold liftRoot
  rw [cube] at value answer
  exact ⟨value, answer⟩

private theorem candidate (x : Nat) :
    ((Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) : Nat) : Fp) = liftRoot x := by
  rw [Field.sqrtCandidate, powMod_eq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, liftRoot]
  simp only [curveB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem square {x : Nat} :
    Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) *
        Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) % fieldPrime =
      (x * x * x + curveB) % fieldPrime ↔ liftRoot (x : Fp) ^ 2 = (x : Fp) ^ 3 + 7 := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, candidate]
  simp only [curveB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [sq, pow_succ, sq]

private theorem value (x : Nat) :
    Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) = (liftRoot (x : Fp)).val := by
  rw [← candidate, ZMod.val_natCast, Nat.mod_eq_of_lt (Field.sqrtCandidate_lt _)]

/-- Without a square root there is no point. -/
theorem liftX_none {x : Nat} (lt : x < fieldPrime) (odd : Bool)
    (no : liftRoot (x : Fp) ^ 2 ≠ (x : Fp) ^ 3 + 7) : liftXWithParity x odd = none := by
  rw [liftXWithParity, ite_eq_left lt]
  exact ite_eq_right fun h => no (square.mp h)

/-- The words of a point with the root, negated if the parity is wrong, are the point that
`liftXWithParity` returns. -/
theorem liftX_ge {xs : List Word} {x : Nat} (lt : x < fieldPrime) (odd : Bool)
    (within : Within xs geBounds) (finite : xs.getD 10 0 = 0) (first : coordinate xs 0 = x)
    (root : liftRoot (x : Fp) ^ 2 = (x : Fp) ^ 3 + 7)
    (second : coordinate xs 5 =
      if ((liftRoot (x : Fp)).val % 2 == 1) == odd then liftRoot (x : Fp)
      else -liftRoot (x : Fp)) :
    ∃ P, liftXWithParity x odd = some P ∧ IsGe xs P.toMathlib := by
  let y := Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime)
  let Y := if (y % 2 == 1) == odd then y else Field.neg y
  have small : Y < fieldPrime := by
    unfold Y
    split
    · exact Field.sqrtCandidate_lt _
    · exact Field.neg_lt _
  have cast : (Y : Fp) = coordinate xs 5 := by
    rw [second, ← value]
    unfold Y
    split
    · exact candidate x
    · rw [Field.neg, ZMod.natCast_mod, Nat.cast_sub (Field.sqrtCandidate_lt _).le,
        ZMod.natCast_self, zero_sub, candidate]
  have equation : curve.toAffine.Equation (x : Fp) (Y : Fp) := by
    rw [Point.curve_equation_iff, ← root, cast, second]
    split <;> ring
  obtain ⟨on, point⟩ := Point.toMathlib_affine_of_cast lt small (x' := coordinate xs 0)
    (y' := coordinate xs 5) first.symm cast
    (first ▸ cast ▸ Point.nonsingular_of_equation equation)
  refine ⟨.affine x Y, ?_, within, ?_⟩
  · rw [liftXWithParity, ite_eq_left lt]
    exact ite_eq_left (square.mpr root)
  · rw [ite_eq_left finite]
    exact ⟨_, point⟩

end BtcLean.Impl.ISA.Secp
