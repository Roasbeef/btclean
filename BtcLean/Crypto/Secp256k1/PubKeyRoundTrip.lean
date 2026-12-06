import BtcLean.Crypto.Secp256k1.SchnorrSign
/-!
  # Round trip of compressed SEC1 public keys

  `Secp256k1.PubKey` proves that parsing the uncompressed (`04`) and hybrid
  (`06`/`07`) encodings of a point on the curve returns the point; those
  encodings carry `y`, so the proof is a matter of byte arithmetic. A
  compressed encoding (`02`/`03`) carries only `x` and the parity of `y`, and
  the parser recovers `y` by a square root. That the recovered `y` is the
  original one needs the completeness of decompression: every `x` of a point
  on the curve lifts, which rests on `p` being prime. This module proves it
  for `liftXWithParity` with either parity request, following
  `liftX_of_onCurve` (in `Secp256k1.SchnorrSign`), and derives the round trip
  of `serializeCompressed`.

  Checked claims:
  - `liftXWithParity_of_onCurve`: for an affine point `(x, y)` on the curve,
    lifting `x` with the parity of `y` returns `(x, y)`.
  - `parseSec1_serializeCompressed`: parsing the compressed SEC1 encoding of
    an affine point on the curve returns that point.
-/

namespace BtcLean.Secp256k1

open Point

/-- The field negation `p - a` of a nonzero reduced element `a` has the
opposite parity to `a`, since `p` is odd. -/
private theorem neg_mod_two_ne {a : Nat} (ha0 : a ≠ 0) (hap : a < fieldPrime) :
    Field.neg a % 2 ≠ a % 2 := by
  have hodd := fieldPrime_odd
  rw [Field.neg, Nat.mod_eq_of_lt (by omega : fieldPrime - a < fieldPrime)]
  omega

/-- The square root `liftXWithParity` returns for the parity request of `y`
(the candidate `Y` or its negation) has the parity of `y` whenever it is
nonzero. -/
private theorem select_mod_two {Y y : Nat} (hlt : Y < fieldPrime) :
    (if (Y % 2 == 1) == (y % 2 == 1) then Y else Field.neg Y) ≠ 0 →
      (if (Y % 2 == 1) == (y % 2 == 1) then Y else Field.neg Y) % 2 = y % 2 := by
  intro h0
  split_ifs at h0 ⊢ with hb
  · rcases Nat.mod_two_eq_zero_or_one Y with hY | hY <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hY, hy] at hb ⊢
  · have hY0 : Y ≠ 0 := by
      rintro rfl
      simp [Field.neg] at h0
    have hflip := neg_mod_two_ne hY0 hlt
    rcases Nat.mod_two_eq_zero_or_one Y with hY | hY <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hY, hy] at hb <;> omega

/-- For an affine point `(x, y)` on the curve, lifting `x` with the request
"`y` odd" set exactly when `y` is odd returns `(x, y)`. -/
theorem liftXWithParity_of_onCurve {x y : Nat} (h : (affine x y).OnCurve) :
    liftXWithParity x (y % 2 == 1) = some (affine x y) := by
  obtain ⟨hx, hy, heq⟩ := h
  have hc : (x * x * x + curveB) % fieldPrime % fieldPrime = (x * x * x + curveB) % fieldPrime :=
    Nat.mod_mod _ _
  have hsq := Field.mul_sqrtCandidate (c := (x * x * x + curveB) % fieldPrime)
    ⟨y, by rw [hc]; exact heq⟩
  rw [Field.mul, hc] at hsq
  have hlt := Field.sqrtCandidate_lt ((x * x * x + curveB) % fieldPrime)
  unfold liftXWithParity
  simp only [hx, ite_true, hsq]
  generalize Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) = Y at hsq hlt
  -- The returned coordinate `Y'` has the requested parity whenever it is
  -- nonzero, and squares to the same value as `y`.
  set Y' := if (Y % 2 == 1) == (y % 2 == 1) then Y else Field.neg Y with hY'
  have hY'lt : Y' < fieldPrime := by
    rw [hY']; split
    · exact hlt
    · exact Field.neg_lt _
  have hY'sq : Y' * Y' % fieldPrime = y * y % fieldPrime := by
    rw [heq, ← hc]
    rw [hY']; split
    · rw [hc]; exact hsq
    · rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Field.natCast_neg hlt.le, neg_mul_neg,
        ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', hc]
      exact hsq
  have hY'par : Y' ≠ 0 → Y' % 2 = y % 2 := select_mod_two hlt
  simp only [Option.some.injEq, affine.injEq, true_and]
  rcases Field.eq_or_eq_neg_of_mul_self hY'lt hy hY'sq with h' | h'
  · exact h'
  · by_cases hy0 : y = 0
    · subst hy0
      rw [h']
      simp [Field.neg]
    · exfalso
      -- `Y' = p - y` is nonzero because `0 < y < p`.
      have hpar := hY'par (by rw [h', Field.neg, Nat.mod_eq_of_lt (by omega)]; omega)
      rw [h'] at hpar
      exact neg_mod_two_ne hy0 hy hpar

/-- Parsing the compressed SEC1 encoding of an affine point on the curve
returns that point. -/
theorem parseSec1_serializeCompressed {x y : Nat} (h : (affine x y).OnCurve) :
    parseSec1 (serializeCompressed (affine x y)) = some (affine x y) := by
  have hx : x < 256 ^ 32 := lt_trans h.1 (by decide)
  have hlift := liftXWithParity_of_onCurve h
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · simp only [hy, Nat.zero_ne_one, beq_false_of_ne, ne_eq, not_false_eq_true] at hlift
    simp [parseSec1, serializeCompressed, natOfBytes_bytesOfNat hx, hy, hlift]
  · simp only [hy, beq_self_eq_true] at hlift
    simp [parseSec1, serializeCompressed, natOfBytes_bytesOfNat hx, hy, hlift]

end BtcLean.Secp256k1
