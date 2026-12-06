import BtcLean.Crypto.Secp256k1.SchnorrSign
import BtcLean.Script.Taproot.Tweak
/-!
  # Key-path signing for a tweaked Taproot key

  BIP341 spends an output by its key path with a BIP340 signature under the
  output key `Q = P + t⋅G`, where `P` is the internal key and
  `t = int(hash_TapTweak(bytes(P) ‖ m))`. The signer holds the secret `d'`
  of `P` and signs with the tweaked secret key (BIP341,
  `taproot_tweak_seckey`): `d` is `d'` adjusted so that `d⋅G` has even `y`,
  and the tweaked key is `(d + t) mod n`.

  `tweakSecKey d' m` is that secret key. The theorems below connect it to
  the public-key construction `tweakPubKey` and to BIP340 verification, so
  that the key-path spend rule's signature check accepts a signature made
  with the tweaked secret key. Like the BIP340 theorems, these rest only on
  proved facts about the curve.

  Checked claims:
  - `tweakPubKey_eq_serializeXOnly_tweakSecKey`: for `d'` in `[1, n-1]`,
    whenever `tweakPubKey` turns the x-only encoding of `d'⋅G` into an
    output key, that key is the x-only encoding of `tweakSecKey d' m ⋅ G`,
    and `tweakSecKey d' m` lies in `[1, n-1]`.
  - `verify_signWithNonce_tweakSecKey`: a BIP340 signature made with
    `tweakSecKey d' m` verifies under the output key `tweakPubKey`
    produces.
-/

namespace BtcLean.Script.Taproot

open BtcLean.Secp256k1 BtcLean.Secp256k1.Point

/-- BIP341 `taproot_tweak_seckey`: the secret key of the output key, from
the internal secret key `d'` and the merkle root: `(d + t) mod n`, where `d`
is `d'` adjusted to even `y` and `t = int(hash_TapTweak(bytes(d'⋅G) ‖ m))`.
BIP341 fails when `t ≥ n`; this function does not check, and the theorems
below exclude that case through their `tweakPubKey` hypothesis. -/
def tweakSecKey (d' : Nat) (merkleRoot : List UInt8) : Nat :=
  (Schnorr.evenScalar d' +
    natOfBytes (tapTweak (serializeXOnly (smul d' generator)) merkleRoot)) % groupOrder

/-- For an internal secret key `d'` in `[1, n-1]`, if tweaking the x-only
encoding of `d'⋅G` towards `merkleRoot` gives the output key `q`, then `q` is
the x-only encoding of `tweakSecKey d' merkleRoot ⋅ G`, and that secret key
lies in `[1, n-1]`. -/
theorem tweakPubKey_eq_serializeXOnly_tweakSecKey {d' : Nat} {merkleRoot : List UInt8}
    {odd : Bool} {q : List UInt8} (hd0 : 0 < d') (hdn : d' < groupOrder)
    (h : tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q)) :
    q = serializeXOnly (smul (tweakSecKey d' merkleRoot) generator) ∧
      0 < tweakSecKey d' merkleRoot ∧ tweakSecKey d' merkleRoot < groupOrder := by
  have hG := generator_onCurve
  have hon := smul_onCurve hG d'
  have hne : smul d' generator ≠ infinity := by
    rw [Ne, smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt hd0 hdn
  have hPd := Schnorr.smul_evenScalar hd0 hdn
  unfold tweakSecKey
  generalize hT : natOfBytes (tapTweak (serializeXOnly (smul d' generator)) merkleRoot) = t at h ⊢
  generalize hP : smul d' generator = P at hon hne hPd h hT
  cases P with
  | infinity => exact absurd rfl hne
  | affine xP yP =>
    have hlift := liftX_of_onCurve hon
    rw [← hPd] at hlift
    have hxP : xP < 256 ^ 32 := lt_trans hon.1 (by decide)
    have hparse : parseXOnly (serializeXOnly (affine xP yP)) =
        some (smul (Schnorr.evenScalar d') generator) := by
      change (if (bytesOfNat 32 xP).length = 32 then liftX (natOfBytes (bytesOfNat 32 xP))
        else none) = _
      rw [ite_eq_left (bytesOfNat_length _ _), natOfBytes_bytesOfNat hxP, hlift]
    unfold tweakPubKey at h
    rw [hparse] at h
    dsimp only at h
    rw [hT] at h
    split_ifs at h with ht
    have hQ : add (smul (Schnorr.evenScalar d') generator) (smul t generator) =
        smul ((Schnorr.evenScalar d' + t) % groupOrder) generator := by
      rw [smul_mod_groupOrder hG smul_groupOrder_generator, smul_add hG]
    rw [hQ] at h
    have hn : 0 < groupOrder := by decide
    generalize hk : (Schnorr.evenScalar d' + t) % groupOrder = k at h
    have hkn : k < groupOrder := hk ▸ Nat.mod_lt _ hn
    generalize hQ' : smul k generator = Q at h
    cases Q with
    | infinity => simp at h
    | affine x y =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨h.2.symm, ?_, hkn⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hQ'
      · exact hk0

/-- For an internal secret key `d'` in `[1, n-1]`, if tweaking the x-only
encoding of `d'⋅G` towards `merkleRoot` gives the output key `q`, then every
BIP340 signature made with the tweaked secret key `tweakSecKey d' merkleRoot`
verifies under `q`. -/
theorem verify_signWithNonce_tweakSecKey {d' k : Nat} {merkleRoot msg sig : List UInt8}
    {odd : Bool} {q : List UInt8} (hd0 : 0 < d') (hdn : d' < groupOrder)
    (h : tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hsig : Schnorr.signWithNonce (tweakSecKey d' merkleRoot) k msg = some sig) :
    Schnorr.verify q msg sig = true := by
  rw [(tweakPubKey_eq_serializeXOnly_tweakSecKey hd0 hdn h).1]
  exact Schnorr.verify_signWithNonce hsig

end BtcLean.Script.Taproot
