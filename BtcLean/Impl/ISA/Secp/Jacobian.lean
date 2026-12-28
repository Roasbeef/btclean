import BtcLean.Crypto.Secp256k1.Cofactor

/-!
  # Points with three coordinates

  The code keeps a point of the curve as `x / z ^ 2` and `y / z ^ 3`.

  Checked claims:
  * The formulas for the double of a point and for the sum of two points are correct.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Secp256k1 (fieldPrime curve)
open WeierstrassCurve

/-- The field of the curve. -/
abbrev Fp := ZMod fieldPrime

/-- The group of the curve. -/
abbrev Group := curve.toAffine.Point

/-- The three coordinates belong to a point other than the point at infinity. -/
def Jacobian (x y z : Fp) (P : Group) : Prop :=
  ∃ X Y h, P = .some X Y h ∧ x = X * z ^ 2 ∧ y = Y * z ^ 3 ∧ z ≠ 0

theorem two_ne : (2 : Fp) ≠ 0 := by
  have : ((2 : Nat) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    decide
  exact_mod_cast this

/-- The second coordinate of a point is not zero. -/
theorem y_ne {X Y : Fp} (h : curve.toAffine.Nonsingular X Y) : Y ≠ 0 := by
  intro zero
  have := (BtcLean.Secp256k1.Point.curve_equation_iff X Y).1 h.1
  rw [zero] at this
  exact BtcLean.Secp256k1.neg_seven_not_cube X (by linear_combination -this)

private theorem some_eq {P : Group} {X Y X' Y' : Fp} {h : curve.toAffine.Nonsingular X Y}
    (eq : P = .some X Y h) (hx : X' = X) (hy : Y' = Y) : ∃ h', P = .some X' Y' h' := by
  subst hx hy
  exact ⟨h, eq⟩

/-- The double of a point. -/
theorem double_some {X Y l : Fp} {h : curve.toAffine.Nonsingular X Y}
    (slope : 2 * Y * l = 3 * X ^ 2) :
    ∃ h', (.some X Y h + .some X Y h : Group) =
      .some (l ^ 2 - 2 * X) (l * (X - (l ^ 2 - 2 * X)) - Y) h' := by
  have hy := y_ne h
  have ne : Y ≠ curve.toAffine.negY X Y := by
    intro eq
    simp only [Affine.negY, curve, zero_mul, sub_zero] at eq
    exact (mul_ne_zero two_ne hy) (by linear_combination eq)
  have eq : curve.toAffine.slope X X Y Y = l := by
    rw [Affine.slope_of_Y_ne rfl ne]
    simp only [Affine.negY, curve, zero_mul, sub_zero, mul_zero, add_zero]
    rw [show Y - -Y = 2 * Y by ring, div_eq_iff (mul_ne_zero two_ne hy)]
    linear_combination -slope
  refine some_eq (Affine.Point.add_of_Y_ne ne) ?_ ?_
  · rw [eq]
    simp only [Affine.addX, curve]
    ring
  · rw [eq]
    simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, curve]
    ring

/-- The sum of two points with different first coordinates. -/
theorem add_some {X Y X' Y' l : Fp} {h : curve.toAffine.Nonsingular X Y}
    {h' : curve.toAffine.Nonsingular X' Y'} (ne : X ≠ X')
    (slope : (X - X') * l = Y - Y') :
    ∃ h'', (.some X Y h + .some X' Y' h' : Group) =
      .some (l ^ 2 - X - X') (l * (X - (l ^ 2 - X - X')) - Y) h'' := by
  have eq : curve.toAffine.slope X X' Y Y' = l := by
    rw [Affine.slope_of_X_ne ne, div_eq_iff (sub_ne_zero.mpr ne)]
    linear_combination -slope
  refine some_eq (Affine.Point.add_of_X_ne ne) ?_ ?_
  · rw [eq]
    simp only [Affine.addX, curve]
    ring
  · rw [eq]
    simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, curve]
    ring

/-- Points with equal first coordinates are equal or opposite. -/
theorem add_same {X Y Y' : Fp} {h : curve.toAffine.Nonsingular X Y}
    {h' : curve.toAffine.Nonsingular X Y'} (ne : Y ≠ Y') :
    (.some X Y h + .some X Y' h' : Group) = 0 :=
  Affine.Point.add_of_Y_eq rfl ((Affine.Y_eq_of_X_eq h.1 h'.1 rfl).resolve_left ne)

variable {x y z x' y' z' l r s t : Fp} {P Q : Group}

/-- The formulas for the double of a point. -/
theorem Jacobian.double (h : Jacobian x y z P) (slope : 2 * l = 3 * x ^ 2)
    (hx : r = l ^ 2 - 2 * (x * y ^ 2)) (hy : s = l * (x * y ^ 2 - r) - y ^ 4) (hz : t = y * z) :
    Jacobian r s t (P + P) := by
  obtain ⟨X, Y, h, rfl, rfl, rfl, nz⟩ := h
  have ny := y_ne h
  obtain ⟨h', eq⟩ := double_some (h := h) (l := l / (Y * z ^ 4)) (by
    field_simp
    linear_combination slope)
  refine ⟨_, _, h', eq, ?_, ?_, ?_⟩
  · rw [hx, hz]
    field_simp
  · rw [hy, hz, hx]
    field_simp
  · rw [hz]
    exact mul_ne_zero (mul_ne_zero ny (pow_ne_zero 3 nz)) nz

/-- The formulas for the sum of two points. The number `u` is the difference of the first
coordinates and `v` the difference of the second ones. -/
theorem Jacobian.add {u v : Fp} (h : Jacobian x y z P) (h' : Jacobian x' y' z' Q)
    (hu : u = x' * z ^ 2 - x * z' ^ 2) (hv : v = y' * z ^ 3 - y * z' ^ 3) (ne : u ≠ 0)
    (hx : r = v ^ 2 - u ^ 3 - 2 * (x * z' ^ 2 * u ^ 2))
    (hy : s = v * (x * z' ^ 2 * u ^ 2 - r) - y * z' ^ 3 * u ^ 3) (hz : t = z * z' * u) :
    Jacobian r s t (P + Q) := by
  obtain ⟨X, Y, h, rfl, rfl, rfl, nz⟩ := h
  obtain ⟨X', Y', h', rfl, rfl, rfl, nz'⟩ := h'
  have hu : u = (X' - X) * (z * z') ^ 2 := by rw [hu]; ring
  have hv : v = (Y' - Y) * (z * z') ^ 3 := by rw [hv]; ring
  have nx : X' - X ≠ 0 := by
    intro zero
    exact ne (by rw [hu, zero, zero_mul])
  obtain ⟨h'', eq⟩ := add_some (h := h) (h' := h') (l := (Y' - Y) / (X' - X))
    (fun eq => nx (by rw [eq, sub_self])) (by
      field_simp
      ring)
  have nt : t ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (mul_ne_zero nz nz') ne
  refine ⟨_, _, h'', eq, ?_, ?_, nt⟩
  · rw [hx, hz, hv, hu]
    field_simp
    ring
  · rw [hy, hx, hz, hv, hu]
    field_simp
    ring

/-- The first coordinates of two points agree if this difference is zero. Then the points are equal
or opposite. -/
theorem Jacobian.same (h : Jacobian x y z P) (h' : Jacobian x' y' z' Q)
    (hx : x' * z ^ 2 = x * z' ^ 2) :
    (y' * z ^ 3 = y * z' ^ 3 → P = Q) ∧ (y' * z ^ 3 ≠ y * z' ^ 3 → P + Q = 0) := by
  obtain ⟨X, Y, h, rfl, rfl, rfl, nz⟩ := h
  obtain ⟨X', Y', h', rfl, rfl, rfl, nz'⟩ := h'
  have scale : z * z' ≠ 0 := mul_ne_zero nz nz'
  have eq : X' = X := mul_right_cancel₀ (pow_ne_zero 2 scale) (by linear_combination hx)
  subst eq
  constructor
  · intro hy
    have eq : Y' = Y := mul_right_cancel₀ (pow_ne_zero 3 scale) (by linear_combination hy)
    subst eq
    rfl
  · intro hy
    exact add_same fun eq => hy (by rw [eq]; ring)

end BtcLean.Impl.ISA.Secp
