import BtcLean.Crypto.Secp256k1.FieldBridge
/-!
  # The field inverse by the extended Euclidean algorithm

  `Field.inv` is Fermat's inverse `a ^ (p - 2) mod p`, about 380 modular
  multiplications of 256-bit numbers. Affine point arithmetic inverts once
  per addition or doubling, so this inverse is most of the time of a
  signature check. `Field.invEuclid` computes the same value with the
  extended Euclidean algorithm, about 150 division steps.
  `Field.inv_eq_invEuclid` proves the two functions equal, and its `csimp`
  attribute makes compiled code that calls `Field.inv` call
  `Field.invEuclid` instead. The definition `Field.inv` and every proof
  about it are unchanged.

  Checked claims:
  - `Field.invLoop_spec`: the loop keeps `x * s ≡ r` for both of its
    remainders, and returns a coefficient `s` with `x * s ≡ gcd`.
  - `Field.inv_eq_invEuclid`: the two inverses are the same function.
-/

namespace BtcLean.Secp256k1

namespace Field

/-- The extended Euclidean loop on the remainders `r₀`, `r₁`, carrying for
each remainder its coefficient `s` with `x * s ≡ r (mod p)` for the number
`x` being inverted; it returns the coefficient of the last nonzero
remainder, the greatest common divisor. -/
def invLoop (r₀ r₁ : Nat) (s₀ s₁ : Int) : Int :=
  if r₁ = 0 then s₀
  else invLoop r₁ (r₀ % r₁) s₁ (s₀ - (r₀ / r₁ : Nat) * s₁)
termination_by r₁
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The field inverse by the extended Euclidean algorithm on `p` and
`a mod p`, reduced to `[0, p)`; it sends multiples of `p` to `0`. -/
def invEuclid (a : Nat) : Nat :=
  (invLoop fieldPrime (a % fieldPrime) 0 1 % (fieldPrime : Int)).toNat

/-- If the coefficients of both remainders satisfy `x * s = r` in `ZMod p`,
the loop returns a coefficient whose product with `x` is the greatest common
divisor of the remainders. -/
theorem invLoop_spec (x : ZMod fieldPrime) :
    ∀ (r₀ r₁ : Nat) (s₀ s₁ : Int), x * s₀ = r₀ → x * s₁ = r₁ →
      x * (invLoop r₀ r₁ s₀ s₁ : ZMod fieldPrime) = (Nat.gcd r₀ r₁ : ZMod fieldPrime)
  | r₀, r₁, s₀, s₁, h₀, h₁ => by
    unfold invLoop
    split_ifs with hr
    · subst hr
      rw [Nat.gcd_zero_right]
      exact h₀
    · have hmod : ((r₀ % r₁ : Nat) : ZMod fieldPrime)
          = r₀ - ((r₀ / r₁ : Nat) : ZMod fieldPrime) * r₁ := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, mul_comm, Nat.mod_add_div]
      have hgcd : Nat.gcd r₁ (r₀ % r₁) = Nat.gcd r₀ r₁ := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      rw [← hgcd]
      refine invLoop_spec x r₁ (r₀ % r₁) s₁ _ h₁ ?_
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hmod, mul_sub, ← h₀, ← h₁]
      ring
termination_by _ r₁ => r₁
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hr)

/-- The Euclidean inverse is the Fermat inverse `Field.inv` on every input,
so compiled code may run either. -/
@[csimp] theorem inv_eq_invEuclid : @inv = @invEuclid := by
  funext a
  have hp : (0 : Int) < fieldPrime := by decide
  have hlt : invEuclid a < fieldPrime := by
    unfold invEuclid
    have := Int.emod_lt_of_pos (invLoop fieldPrime (a % fieldPrime) 0 1) hp
    omega
  have hinv : inv a < fieldPrime := powMod_lt _ _ _ fieldPrime_pos
  rw [← natCast_inj hinv hlt, natCast_inv]
  have hcast : ((invEuclid a : Nat) : ZMod fieldPrime)
      = (invLoop fieldPrime (a % fieldPrime) 0 1 : ZMod fieldPrime) := by
    unfold invEuclid
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), ZMod.intCast_mod]
  rw [hcast]
  have hspec := invLoop_spec (a : ZMod fieldPrime) fieldPrime (a % fieldPrime) 0 1
    (by simp) (by simp)
  by_cases hzero : a % fieldPrime = 0
  · have ha : (a : ZMod fieldPrime) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      exact hzero
    rw [ha, inv_zero, hzero]
    unfold invLoop
    simp
  · have hcoprime : Nat.gcd fieldPrime (a % fieldPrime) = 1 :=
      (Nat.Prime.coprime_iff_not_dvd fieldPrime_prime).mpr
        fun hdvd => hzero (Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt _ fieldPrime_pos))
    rw [hcoprime, Nat.cast_one] at hspec
    exact (eq_inv_of_mul_eq_one_right hspec).symm

end Field

end BtcLean.Secp256k1
