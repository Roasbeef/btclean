import BtcLean.Crypto.Secp256k1.Order
import BtcLean.Crypto.Secp256k1.FieldBridge
import BtcLean.Crypto.Secp256k1.Schnorr
/-!
  # BIP340 Schnorr signing, and completeness of verification

  `Schnorr.signWithNonce d' k' m` is the "Default Signing" algorithm of
  BIP340 with the secret key `d'` and the nonce `k'` given as numbers:

  1. Fail unless `d'` and `k'` are in `[1, n-1]`.
  2. `P = d'⋅G`; `d = d'` if `P` has even `y`, else `n - d'`.
  3. `R = k'⋅G`; `k = k'` if `R` has even `y`, else `n - k'`.
  4. `e = int(hash_BIP0340/challenge(bytes(R) ‖ bytes(P) ‖ m)) mod n`.
  5. The signature is `bytes(R) ‖ bytes((k + e⋅d) mod n)`.

  `Schnorr.sign sk a m` adds BIP340's deterministic nonce derivation:
  `t = bytes(d) xor hash_BIP0340/aux(a)`,
  `k' = int(hash_BIP0340/nonce(t ‖ bytes(P) ‖ m)) mod n`, then
  `signWithNonce`. BIP340 takes `sk` and `a` to be 32 bytes; `sign` reads
  `sk` as a big-endian number whatever its length.

  BIP340's signing algorithm ends by running verification on the new
  signature and failing if it rejects. Both functions here omit that step on
  purpose: with it, completeness would hold by construction and say
  nothing. The theorems below show that the step never fires.

  The proofs rest on the group law (`Secp256k1.GroupLaw`), `n • G = O`
  (`Secp256k1.Order`) and the primality of `p` (`Secp256k1.Primality`,
  through `Secp256k1.FieldBridge`, for the square roots in `lift_x`), all
  of them theorems. Nothing is assumed about the tagged hashes. Soundness
  (unforgeability) is not stated.

  Checked claims:
  - `Field.eq_or_eq_neg_of_mul_self`: two reduced field elements with the
    same square are equal or negatives of each other.
  - `liftX_of_onCurve`: for an affine point `(x, y)` on the curve,
    `lift_x(x)` returns the point if `y` is even and its negation if `y` is
    odd. This is the completeness of `lift_x`.
  - `smul_evenScalar`: for `a` in `[1, n-1]`, negating `a` modulo `n` when
    `a⋅G` has odd `y` gives the even-`y` point with the same `x`.
  - `verify_signWithNonce`: verification accepts every signature
    `signWithNonce` produces, under the x-only encoding of `d'⋅G`, for every
    message.
  - `verify_sign`: the same for the deterministic `sign`, under the x-only
    encoding of `int(sk)⋅G`.
-/

namespace BtcLean.Secp256k1

open Point

namespace Field

/-- Two reduced field elements with the same square modulo `p` are equal, or
one is the field negation of the other. -/
theorem eq_or_eq_neg_of_mul_self {a b : Nat} (ha : a < fieldPrime) (hb : b < fieldPrime)
    (h : a * a % fieldPrime = b * b % fieldPrime) : a = b ∨ a = neg b := by
  have hsq : (a : ZMod fieldPrime) ^ 2 = (b : ZMod fieldPrime) ^ 2 := by
    rw [pow_two, pow_two, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
  · exact Or.inl ((natCast_inj ha hb).1 h')
  · right
    rw [← natCast_neg hb.le] at h'
    exact (natCast_inj ha (neg_lt b)).1 h'

end Field

/-- For an affine point `(x, y)` on the curve, BIP340 `lift_x(x)` returns
the point itself if `y` is even and its negation if `y` is odd. -/
theorem liftX_of_onCurve {x y : Nat} (h : (affine x y).OnCurve) :
    liftX x = some (if (affine x y).HasEvenY then affine x y else (affine x y).neg) := by
  obtain ⟨hx, hy, heq⟩ := h
  have hodd := fieldPrime_odd
  have hc : (x * x * x + curveB) % fieldPrime % fieldPrime = (x * x * x + curveB) % fieldPrime :=
    Nat.mod_mod _ _
  have hsq := Field.mul_sqrtCandidate (c := (x * x * x + curveB) % fieldPrime)
    ⟨y, by rw [hc]; exact heq⟩
  rw [Field.mul, hc] at hsq
  have hlt := Field.sqrtCandidate_lt ((x * x * x + curveB) % fieldPrime)
  unfold liftX liftXWithParity
  simp only [hx, ite_true, hsq]
  generalize Field.sqrtCandidate ((x * x * x + curveB) % fieldPrime) = Y at hsq hlt
  -- The returned coordinate `Y'` is even and squares to the same value as `y`.
  set Y' := if (Y % 2 == 1) == false then Y else Field.neg Y with hY'
  have hY'lt : Y' < fieldPrime := by
    rw [hY']; split
    · exact hlt
    · exact Field.neg_lt _
  have hY'even : Y' % 2 = 0 := by
    rw [hY']
    by_cases hYo : Y % 2 = 1
    · rw [ite_eq_right (by simp [hYo]), Field.neg,
        Nat.mod_eq_of_lt (by omega : fieldPrime - Y < fieldPrime)]
      omega
    · rw [ite_eq_left (by simp [hYo])]
      omega
  have hY'sq : Y' * Y' % fieldPrime = y * y % fieldPrime := by
    rw [heq, ← hc]
    rw [hY']; split
    · rw [hc]; exact hsq
    · rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Field.natCast_neg hlt.le, neg_mul_neg,
        ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', hc]
      exact hsq
  simp only [Option.some.injEq]
  rcases Field.eq_or_eq_neg_of_mul_self hY'lt hy hY'sq with h' | h'
  · have hev : (affine x y).HasEvenY := by change y % 2 = 0; omega
    rw [ite_eq_left hev, h']
  · by_cases hy0 : y = 0
    · subst hy0
      have hev : (affine x 0).HasEvenY := by change 0 % 2 = 0; rfl
      rw [ite_eq_left hev, h']
      simp [Field.neg]
    · have hneg : Field.neg y = fieldPrime - y := by
        rw [Field.neg, Nat.mod_eq_of_lt (by omega)]
      have hev : ¬(affine x y).HasEvenY := by change ¬y % 2 = 0; omega
      rw [ite_eq_right hev, h']
      rfl

namespace Schnorr

/-- BIP340's adjustment of a scalar `a` to the point `a⋅G`: `a` itself if
`a⋅G` has even `y`, otherwise `n - a`. -/
def evenScalar (a : Nat) : Nat := if (smul a generator).HasEvenY then a else groupOrder - a

/-- For `a` in `[1, n-1]`, `evenScalar a ⋅ G` is `a⋅G` if that point has
even `y`, and its negation otherwise. -/
theorem smul_evenScalar {a : Nat} (ha0 : 0 < a) (han : a < groupOrder) :
    smul (evenScalar a) generator =
      if (smul a generator).HasEvenY then smul a generator else (smul a generator).neg := by
  unfold evenScalar
  split
  · rfl
  · have := smul_groupOrder_sub generator_onCurve smul_groupOrder_generator han
    rwa [Nat.mod_eq_of_lt (by omega : groupOrder - a < groupOrder)] at this

/-- BIP340 signing of `msg` with the secret key `d'` and the nonce `k'`
given as numbers: `none` unless both are in `[1, n-1]`, otherwise
`bytes(R) ‖ bytes((k + e⋅d) mod n)` with `R = k'⋅G` and `d`, `k` adjusted to
even `y`. -/
def signWithNonce (d' k' : Nat) (msg : List UInt8) : Option (List UInt8) :=
  if 0 < d' ∧ d' < groupOrder ∧ 0 < k' ∧ k' < groupOrder then
    let P := smul d' generator
    let R := smul k' generator
    let rBytes := serializeXOnly R
    let e := challenge rBytes P msg
    some (rBytes ++ bytesOfNat 32 ((evenScalar k' + e * evenScalar d') % groupOrder))
  else none

/-- BIP340 default signing of `msg` with the secret key `sk` and the
auxiliary random data `aux`: the nonce is
`int(hash_BIP0340/nonce(bytes(d) xor hash_BIP0340/aux(aux) ‖ bytes(P) ‖ msg)) mod n`. -/
def sign (sk aux msg : List UInt8) : Option (List UInt8) :=
  let d' := natOfBytes sk
  let P := smul d' generator
  let t := List.zipWith (· ^^^ ·) (bytesOfNat 32 (evenScalar d')) (taggedHash "BIP0340/aux" aux)
  let k' := natOfBytes (taggedHash "BIP0340/nonce" (t ++ serializeXOnly P ++ msg)) % groupOrder
  signWithNonce d' k' msg

/-- For `a` in `[1, n-1]`, `a⋅G` is an affine point on the curve. -/
private theorem smul_generator_affine {a : Nat} (ha0 : 0 < a) (han : a < groupOrder) :
    ∃ x y, smul a generator = affine x y ∧ (affine x y).OnCurve := by
  have hon := smul_onCurve generator_onCurve a
  have hne : smul a generator ≠ infinity := by
    rw [Ne, smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt ha0 han
  generalize smul a generator = Q at hon hne
  cases Q with
  | infinity => exact absurd rfl hne
  | affine x y => exact ⟨x, y, rfl, hon⟩

/-- Verification accepts every signature `signWithNonce d' k' msg` produces,
under the x-only encoding of `d'⋅G`, on the same message. -/
theorem verify_signWithNonce {d' k' : Nat} {msg sig : List UInt8}
    (h : signWithNonce d' k' msg = some sig) :
    verify (serializeXOnly (smul d' generator)) msg sig = true := by
  unfold signWithNonce at h
  split_ifs at h with hb
  obtain ⟨hd0, hdn, hk0, hkn⟩ := hb
  simp only [Option.some.injEq] at h
  subst h
  have hG := generator_onCurve
  obtain ⟨xP, yP, hP, hPon⟩ := smul_generator_affine hd0 hdn
  obtain ⟨xR, yR, hR, hRon⟩ := smul_generator_affine hk0 hkn
  -- The even-`y` points `P'` and `R'` are `d⋅G` and `k⋅G`, and `lift_x` returns them.
  have hPd := smul_evenScalar hd0 hdn
  have hRk := smul_evenScalar hk0 hkn
  rw [hP] at hPd
  rw [hR] at hRk
  have hliftP := liftX_of_onCurve hPon
  have hliftR := liftX_of_onCurve hRon
  generalize hP' : (if (affine xP yP).HasEvenY then affine xP yP else (affine xP yP).neg) = P'
    at hPd hliftP
  generalize hR' : (if (affine xR yR).HasEvenY then affine xR yR else (affine xR yR).neg) = R'
    at hRk hliftR
  have hP'on : P'.OnCurve := liftX_onCurve hliftP
  have hR'even : R'.HasEvenY := liftX_hasEvenY hliftR
  have hP'x : serializeXOnly P' = bytesOfNat 32 xP := by
    rw [← hP']; split <;> rfl
  have hR'x : ∃ y, R' = affine xR y := by
    rw [← hR']; split
    · exact ⟨yR, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨yR', rfl⟩ := hR'x
  have hxP := hPon.1
  have hxR := hRon.1
  rw [hP, hR]
  simp only [serializeXOnly]
  -- The verification equation: `s⋅G - e⋅P' = R'`.
  set e := challenge (bytesOfNat 32 xR) (affine xP yP) msg with he
  set sv := (evenScalar k' + e * evenScalar d') % groupOrder with hsv
  have hsvn : sv < groupOrder := Nat.mod_lt _ (by decide)
  have hchal : challenge (bytesOfNat 32 xR) P' msg = e := by
    rw [he]
    unfold challenge
    rw [hP'x]
    rfl
  have hX := smul_onCurve hP'on e
  have hRv : add (smul sv generator) (smul e P').neg = affine xR yR' := by
    rw [hsv, smul_mod_groupOrder hG smul_groupOrder_generator, smul_add hG, smul_mul hG, hPd,
      hRk, Point.add_assoc (liftX_onCurve hliftR) hX (neg_onCurve hX), add_neg_self hX,
      add_infinity_right]
  -- The byte-level reading of the key and the signature.
  have hsig := bytesOfNat_length 32 xR
  have hsv256 : sv < 256 ^ 32 := lt_trans hsvn (by decide)
  have hxP256 : xP < 256 ^ 32 := lt_trans hxP (by decide)
  have hxR256 : xR < 256 ^ 32 := lt_trans hxR (by decide)
  unfold verify
  rw [List.take_left' hsig, List.drop_left' hsig, natOfBytes_bytesOfNat hxP256,
    natOfBytes_bytesOfNat hxR256, natOfBytes_bytesOfNat hsv256, hliftP]
  simp only [bytesOfNat_length, List.length_append, hxR, hsvn, and_self, ite_true, hchal, hRv,
    acceptsNonce]
  change yR' % 2 = 0 at hR'even
  simp [hR'even]

/-- Verification accepts every signature the deterministic `sign sk aux msg`
produces, under the x-only encoding of `int(sk)⋅G`, on the same message. -/
theorem verify_sign {sk aux msg sig : List UInt8} (h : sign sk aux msg = some sig) :
    verify (serializeXOnly (smul (natOfBytes sk) generator)) msg sig = true :=
  verify_signWithNonce h

end Schnorr

end BtcLean.Secp256k1
