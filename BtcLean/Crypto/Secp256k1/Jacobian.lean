import BtcLean.Crypto.Secp256k1.FieldBridge
import BtcLean.Crypto.Secp256k1.Point
/-!
  # Scalar multiplication in Jacobian coordinates

  `Point.smul` doubles and adds in affine coordinates, so every step inverts
  a field element, and the inversions are most of the time of a signature
  check. This module runs the same double-and-add in Jacobian coordinates:
  `(X, Y, Z)` stands for the affine point `(X / Z², Y / Z³)`, and `Z = 0` for
  the point at infinity. Doubling and adding an affine point then need no
  inversion; one inversion converts the result back
  (`JacobianPoint.toAffine`).

  The formulas are the standard ones for `a = 0` (doubling `dbl-2009-l`,
  mixed addition `madd-2007-bl` without the `2` factors, as in
  libsecp256k1). They are proved to agree with the affine `Point.double` and
  `Point.add` on reduced coordinates, special cases included: the result of
  each Jacobian step converts to the affine step on the converted inputs.
  The proofs read the `Nat` field operations as `ZMod p` operations
  (`Secp256k1.FieldBridge`) and close each identity with `field_simp` and
  `ring`; no curve equation is needed, since neither form reads `b`.

  `Point.smulFast` runs the Jacobian scalar multiplication on a point with
  reduced coordinates and `Point.smul` on any other point, so it is equal to
  `Point.smul` on every input (`Point.smul_eq_smulFast`). That theorem
  carries the `csimp` attribute, so compiled code in the modules that
  import this one (the signature checks of `Ecdsa`, `Schnorr` and the
  Taproot tweak, through `PubKey`) runs `smulFast` where the source says
  `smul`. The definition `Point.smul` and every proof about it are
  unchanged.

  Checked claims:
  - `JacobianPoint.toAffine_double`: on reduced coordinates, the converted
    Jacobian double is the affine double of the converted point.
  - `JacobianPoint.toAffine_addPoint`: on reduced coordinates, the converted
    Jacobian sum with an affine point is the affine sum.
  - `JacobianPoint.toAffine_smul`: for a reduced point, the converted
    Jacobian scalar multiple is `Point.smul`.
  - `Point.smul_eq_smulFast`: `Point.smul` and `Point.smulFast` are the same
    function.
-/

namespace BtcLean.Secp256k1

open BtcLean.Secp256k1.Field

/-- Both coordinates of an affine point are reduced modulo `p`; the point at
infinity counts as reduced. -/
def Point.isReduced : Point → Bool
  | .infinity => true
  | .affine x y => decide (x < fieldPrime) && decide (y < fieldPrime)

/-- A point in Jacobian coordinates: `(X, Y, Z)` with `Z ≠ 0` stands for the
affine point `(X / Z², Y / Z³)`, and `Z = 0` for the point at infinity. -/
structure JacobianPoint where
  /-- The `X` coordinate. -/
  x : Nat
  /-- The `Y` coordinate. -/
  y : Nat
  /-- The `Z` coordinate; zero for the point at infinity. -/
  z : Nat

namespace JacobianPoint

/-- The point at infinity in Jacobian coordinates. -/
def infinity : JacobianPoint := ⟨1, 1, 0⟩

/-- All three coordinates are reduced modulo `p`. -/
def Reduced (J : JacobianPoint) : Prop :=
  J.x < fieldPrime ∧ J.y < fieldPrime ∧ J.z < fieldPrime

/-- The affine point a Jacobian point stands for, computed with one field
inversion. -/
def toAffine (J : JacobianPoint) : Point :=
  if J.z = 0 then .infinity
  else
    let zi := inv J.z
    let zi2 := mul zi zi
    .affine (mul J.x zi2) (mul J.y (mul zi2 zi))

/-- Jacobian doubling for `a = 0`: with `D = 4XY²` and `E = 3X²`,
`X₃ = E² - 2D`, `Y₃ = E(D - X₃) - 8Y⁴`, `Z₃ = 2YZ`; the point at infinity and
a point with `Y = 0` double to the point at infinity. -/
def double (J : JacobianPoint) : JacobianPoint :=
  if J.z = 0 ∨ J.y = 0 then infinity
  else
    let yy := mul J.y J.y
    let d := mul 4 (mul J.x yy)
    let e := mul 3 (mul J.x J.x)
    let x₃ := sub (mul e e) (mul 2 d)
    ⟨x₃, sub (mul e (sub d x₃)) (mul 8 (mul yy yy)), mul 2 (mul J.y J.z)⟩

/-- Mixed addition of a Jacobian point and the affine point `(x₂, y₂)`:
with `H = x₂Z² - X` and `R = y₂Z³ - Y`, `X₃ = R² - H³ - 2XH²`,
`Y₃ = R(XH² - X₃) - YH³`, `Z₃ = ZH`. When `H = 0` the points have the same
`x`, and the sum is the double (`R = 0`) or the point at infinity. -/
def addAffine (J : JacobianPoint) (x₂ y₂ : Nat) : JacobianPoint :=
  if J.z = 0 then ⟨x₂, y₂, 1⟩
  else
    let zz := mul J.z J.z
    let h := sub (mul x₂ zz) J.x
    let r := sub (mul y₂ (mul J.z zz)) J.y
    if h = 0 then (if r = 0 then double J else infinity)
    else
      let hh := mul h h
      let hhh := mul h hh
      let v := mul J.x hh
      let x₃ := sub (sub (mul r r) hhh) (mul 2 v)
      ⟨x₃, sub (mul r (sub v x₃)) (mul J.y hhh), mul J.z h⟩

/-- The sum of a Jacobian point and an affine point. -/
def addPoint (J : JacobianPoint) : Point → JacobianPoint
  | .infinity => J
  | .affine x₂ y₂ => addAffine J x₂ y₂

/-- Scalar multiplication by double-and-add on the binary digits of `k`, in
Jacobian coordinates, with the same recursion as `Point.smul`. -/
def smul (k : Nat) (P : Point) : JacobianPoint :=
  if k = 0 then infinity
  else
    let half := double (smul (k / 2) P)
    if k % 2 = 1 then addPoint half P else half
termination_by k
decreasing_by omega

/-! ## Reading the field operations in `ZMod p` -/

/-- A reduced value is zero exactly when its cast to `ZMod p` is. -/
private theorem natCast_eq_zero_iff_of_lt {n : Nat} (h : n < fieldPrime) :
    (n : ZMod fieldPrime) = 0 ↔ n = 0 := by
  rw [← Nat.cast_zero, natCast_inj h fieldPrime_pos]

/-- The cast of a field difference whose subtrahend is reduced. -/
private theorem natCast_sub' (a : Nat) {b : Nat} (hb : b < fieldPrime) :
    ((sub a b : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime) - b :=
  natCast_sub a hb.le

/-- Two is not zero in `ZMod p`. -/
private theorem two_ne_zero' : (2 : ZMod fieldPrime) ≠ 0 := by
  have h := (natCast_eq_zero_iff_of_lt (n := 2) (by decide)).not.mpr (by decide)
  simpa using h

/-- Push the casts of the field operations of a reduced expression into
`ZMod p`. -/
local syntax "field_cast" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| field_cast $[$loc]?) =>
    `(tactic| simp only [natCast_mul, natCast_add, natCast_inv, Nat.cast_ofNat,
      natCast_sub' _ (sub_lt _ _), natCast_sub' _ (mul_lt _ _), natCast_sub' _ (add_lt _ _)]
      $[$loc]?)

/-- Two affine points with reduced coordinates are equal when their
coordinates have equal casts. -/
private theorem affine_eq_of_cast {a b c d : Nat} (ha : a < fieldPrime) (hb : b < fieldPrime)
    (hc : c < fieldPrime) (hd : d < fieldPrime)
    (hac : (a : ZMod fieldPrime) = c) (hbd : (b : ZMod fieldPrime) = d) :
    Point.affine a b = Point.affine c d := by
  rw [(natCast_inj ha hc).mp hac, (natCast_inj hb hd).mp hbd]

/-! ## Reducedness -/

/-- The point at infinity is reduced. -/
theorem reduced_infinity : infinity.Reduced := by
  exact ⟨show 1 < fieldPrime by decide, show 1 < fieldPrime by decide,
    show 0 < fieldPrime by decide⟩

/-- Doubling keeps coordinates reduced. -/
theorem reduced_double (J : JacobianPoint) : J.double.Reduced := by
  unfold double
  dsimp only
  split_ifs
  · exact reduced_infinity
  · exact ⟨sub_lt _ _, sub_lt _ _, mul_lt _ _⟩

/-- Adding a reduced affine point keeps coordinates reduced. -/
theorem reduced_addAffine (J : JacobianPoint) {x₂ y₂ : Nat} (hx : x₂ < fieldPrime)
    (hy : y₂ < fieldPrime) : (J.addAffine x₂ y₂).Reduced := by
  unfold addAffine
  dsimp only
  split_ifs
  · exact ⟨hx, hy, show 1 < fieldPrime by decide⟩
  · exact reduced_double J
  · exact reduced_infinity
  · exact ⟨sub_lt _ _, sub_lt _ _, mul_lt _ _⟩

/-! ## Agreement with the affine steps -/

/-- On reduced coordinates, the Jacobian double converts to the affine
double of the converted point. -/
theorem toAffine_double {J : JacobianPoint} (hJ : J.Reduced) :
    J.double.toAffine = Point.double J.toAffine := by
  obtain ⟨hX, hY, hZ⟩ := hJ
  by_cases hz : J.z = 0
  · simp [double, toAffine, hz, infinity, Point.double]
  by_cases hy : J.y = 0
  · simp only [double, toAffine, hz, hy, or_true, ↓reduceIte, infinity, Point.double]
    simp [mul]
  have hzc : (J.z : ZMod fieldPrime) ≠ 0 := (natCast_eq_zero_iff_of_lt hZ).not.mpr hz
  have hyc : (J.y : ZMod fieldPrime) ≠ 0 := (natCast_eq_zero_iff_of_lt hY).not.mpr hy
  have h2 := two_ne_zero'
  -- The doubled point has a nonzero `Z`.
  have hz₃ : mul 2 (mul J.y J.z) ≠ 0 := by
    rw [Ne, ← natCast_eq_zero_iff_of_lt (mul_lt _ _)]
    field_cast
    exact mul_ne_zero h2 (mul_ne_zero hyc hzc)
  -- The converted point has a nonzero `y`.
  have hy₁ : mul J.y (mul (mul (inv J.z) (inv J.z)) (inv J.z)) ≠ 0 := by
    rw [Ne, ← natCast_eq_zero_iff_of_lt (mul_lt _ _)]
    field_cast
    exact mul_ne_zero hyc (by simp [hzc])
  simp only [double, toAffine, hz, hy, or_self, ↓reduceIte, hz₃, Point.double, hy₁,
    Point.ofSlope]
  refine affine_eq_of_cast (mul_lt _ _) (mul_lt _ _) (sub_lt _ _) (sub_lt _ _) ?_ ?_
  · field_cast
    field_simp
    ring
  · field_cast
    field_simp
    ring

/-- On reduced coordinates, the Jacobian sum with a reduced affine point
converts to the affine sum of the converted point and that point. -/
theorem toAffine_addAffine {J : JacobianPoint} (hJ : J.Reduced) {x₂ y₂ : Nat}
    (hx₂ : x₂ < fieldPrime) (hy₂ : y₂ < fieldPrime) :
    (J.addAffine x₂ y₂).toAffine = Point.add J.toAffine (.affine x₂ y₂) := by
  obtain ⟨hX, hY, hZ⟩ := hJ
  by_cases hz : J.z = 0
  · simp only [addAffine, toAffine, hz, ↓reduceIte, Point.add, one_ne_zero]
    refine affine_eq_of_cast (mul_lt _ _) (mul_lt _ _) hx₂ hy₂ ?_ ?_ <;>
      · field_cast
        simp
  have hzc : (J.z : ZMod fieldPrime) ≠ 0 := (natCast_eq_zero_iff_of_lt hZ).not.mpr hz
  have hsx : ∀ a, ((sub a J.x : Nat) : ZMod fieldPrime) = a - J.x := fun a => natCast_sub' a hX
  have hsy : ∀ a, ((sub a J.y : Nat) : ZMod fieldPrime) = a - J.y := fun a => natCast_sub' a hY
  have hsx₂ : ∀ a, ((sub a x₂ : Nat) : ZMod fieldPrime) = a - x₂ := fun a => natCast_sub' a hx₂
  -- The coordinates of the converted point, and the two tests of `Point.add`.
  set x₁ := mul J.x (mul (inv J.z) (inv J.z)) with hx₁
  set y₁ := mul J.y (mul (mul (inv J.z) (inv J.z)) (inv J.z)) with hy₁
  set h := sub (mul x₂ (mul J.z J.z)) J.x with hh
  set r := sub (mul y₂ (mul J.z (mul J.z J.z))) J.y with hr
  have hxh : x₁ = x₂ ↔ h = 0 := by
    rw [← natCast_inj (mul_lt _ _) hx₂, ← natCast_eq_zero_iff_of_lt (sub_lt _ _)]
    simp only [natCast_mul, natCast_inv, hsx]
    rw [sub_eq_zero]
    constructor
    · intro e
      rw [← e]
      field_simp
    · intro e
      rw [← e]
      field_simp
  have hyr : y₁ = y₂ ↔ r = 0 := by
    rw [← natCast_inj (mul_lt _ _) hy₂, ← natCast_eq_zero_iff_of_lt (sub_lt _ _)]
    simp only [natCast_mul, natCast_inv, hsy]
    rw [sub_eq_zero]
    constructor
    · intro e
      rw [← e]
      field_simp
    · intro e
      rw [← e]
      field_simp
  have hJaff : J.toAffine = .affine x₁ y₁ := by simp [toAffine, hz, hx₁, hy₁]
  rw [hJaff]
  by_cases hh0 : h = 0
  · have hxe : x₁ = x₂ := hxh.mpr hh0
    by_cases hr0 : r = 0
    · have hye : y₁ = y₂ := hyr.mpr hr0
      simp only [addAffine, hz, ↓reduceIte, ← hh, ← hr, hh0, hr0, Point.add, hxe, hye]
      rw [toAffine_double ⟨hX, hY, hZ⟩, hJaff, hxe, hye]
    · have hye : ¬ y₁ = y₂ := fun e => hr0 (hyr.mp e)
      simp only [addAffine, hz, ↓reduceIte, ← hh, ← hr, hh0, hr0, Point.add, hxe, hye]
      simp [toAffine, infinity]
  · have hxe : ¬ x₁ = x₂ := fun e => hh0 (hxh.mp e)
    have hhc : (h : ZMod fieldPrime) ≠ 0 := (natCast_eq_zero_iff_of_lt (sub_lt _ _)).not.mpr hh0
    have hz₃ : mul J.z h ≠ 0 := by
      rw [Ne, ← natCast_eq_zero_iff_of_lt (mul_lt _ _)]
      field_cast
      exact mul_ne_zero hzc hhc
    have hhc' : (x₂ : ZMod fieldPrime) * (J.z * J.z) - J.x ≠ 0 := by
      rw [hh] at hhc
      simp only [hsx] at hhc
      field_cast at hhc
      exact hhc
    simp only [addAffine, hz, ↓reduceIte, ← hh, ← hr, hh0, Point.add, hxe, toAffine, hz₃,
      Point.ofSlope]
    obtain ⟨H, hHdef⟩ : ∃ H : ZMod fieldPrime, H = (x₂ : ZMod fieldPrime) * (J.z * J.z) - J.x :=
      ⟨_, rfl⟩
    have hH : H ≠ 0 := hHdef ▸ hhc'
    have hx₂H : (x₂ : ZMod fieldPrime) = (H + J.x) / (J.z * J.z) := by
      rw [hHdef]
      field_simp
      ring
    refine affine_eq_of_cast (mul_lt _ _) (mul_lt _ _) (sub_lt _ _) (sub_lt _ _) ?_ ?_
    · rw [hh, hr, hx₁, hy₁]
      simp only [natCast_mul, natCast_inv, Nat.cast_ofNat, natCast_sub' _ (mul_lt _ _), hsx, hsy,
        hsx₂]
      rw [← hHdef, hx₂H]
      field_simp
      ring_nf
      field_simp
    · rw [hh, hr, hx₁, hy₁]
      simp only [natCast_mul, natCast_inv, Nat.cast_ofNat, natCast_sub' _ (sub_lt _ _),
        natCast_sub' _ (mul_lt _ _), hsx, hsy, hsx₂]
      rw [← hHdef, hx₂H]
      field_simp
      ring_nf
      field_simp
      ring

/-- On reduced coordinates, the Jacobian sum with a reduced affine point
converts to the affine sum. -/
theorem toAffine_addPoint {J : JacobianPoint} (hJ : J.Reduced) {P : Point}
    (hP : P.isReduced = true) : (J.addPoint P).toAffine = Point.add J.toAffine P := by
  cases P with
  | infinity => simp [addPoint]
  | affine x₂ y₂ =>
    simp only [Point.isReduced, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact toAffine_addAffine hJ hP.1 hP.2

/-- For a reduced point, every Jacobian scalar multiple has reduced
coordinates. -/
theorem reduced_smul {P : Point} (hP : P.isReduced = true) (k : Nat) : (smul k P).Reduced := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [smul]
    split_ifs with hk hodd
    · exact reduced_infinity
    · cases P with
      | infinity => exact reduced_double _
      | affine x y =>
        simp only [Point.isReduced, Bool.and_eq_true, decide_eq_true_eq] at hP
        exact reduced_addAffine _ hP.1 hP.2
    · exact reduced_double _

/-- For a reduced point, the Jacobian scalar multiple converts to
`Point.smul`. -/
theorem toAffine_smul {P : Point} (hP : P.isReduced = true) (k : Nat) :
    (smul k P).toAffine = Point.smul k P := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [smul, Point.smul]
    by_cases hk : k = 0
    · simp [hk, toAffine, infinity]
    · have hhalf := ih (k / 2) (by omega)
      have hred := reduced_smul hP (k / 2)
      simp only [hk, ↓reduceIte]
      split_ifs with hodd
      · rw [toAffine_addPoint (reduced_double _) hP, toAffine_double hred, hhalf]
      · rw [toAffine_double hred, hhalf]

end JacobianPoint

/-- Scalar multiplication in Jacobian coordinates for a point with reduced
coordinates, and `Point.smul` for any other point. -/
def Point.smulFast (k : Nat) (P : Point) : Point :=
  if P.isReduced then (JacobianPoint.smul k P).toAffine else Point.smul k P

/-- `Point.smul` and `Point.smulFast` are the same function, so compiled code
may run either. -/
@[csimp] theorem Point.smul_eq_smulFast : @Point.smul = @Point.smulFast := by
  funext k P
  by_cases h : P.isReduced = true
  · simp [Point.smulFast, h, JacobianPoint.toAffine_smul]
  · simp [Point.smulFast, h]

end BtcLean.Secp256k1
