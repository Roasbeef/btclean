import BtcLean.Crypto.Secp256k1.Order
import BtcLean.Crypto.Secp256k1.DerEncode
import BtcLean.Crypto.Secp256k1.PubKeyRoundTrip
/-!
  # ECDSA signing, and completeness of verification

  `Ecdsa.sign d k z` is textbook ECDSA signing (SEC 1 v2, §4.1.3) with the
  nonce `k` given explicitly:

  1. `R = k·G`; fail if `R = O`.
  2. `r = x(R) mod n`; `s = k⁻¹ (z + r·d) mod n`, with `z` reduced modulo `n`.
  3. Fail if `r = 0` or `s = 0`; otherwise the signature is `(r, s)`.

  This is a specification of what a signature is, not an implementation: it
  is not constant-time, and how `k` is chosen (RFC 6979, or a random draw)
  is left to the caller. `Tests/SignVerify.lean` derives `k` by RFC 6979 for
  its vectors.

  The completeness theorems say that verification accepts what signing
  produces. They are stated over the specification's own `verify`,
  `verifyLowS` and `verifyEncoded`, the functions the Script spend rule
  calls for `OP_CHECKSIG`, and they rest on the group law
  (`Secp256k1.GroupLaw`), `n • G = O` (`Secp256k1.Order`) and the primality
  of `n` (`Secp256k1.Primality`), all of them theorems. Nothing is assumed
  about the hash or about the hardness of discrete logarithms; soundness
  (unforgeability) is not stated.

  Checked claims:
  - `verify_eq_true_of_mul_eq`: verification accepts `(r, s)` under `d·G`
    whenever some nonce `k` has `x(k·G) mod n = r` and
    `s·k ≡ z + r·d (mod n)`, with `r` and `s` in `[1, n-1]`. This is the
    verification equation read as a sufficient condition.
  - `sign_lt`: a produced signature has both components in `[1, n-1]`.
  - `verify_sign`: for `d` and `k` in `[1, n-1]`, verification accepts the
    signature `sign d k z` under `d·G`.
  - `verify_sign_sub`: it also accepts `(r, n - s)`, the signature's
    high-S/low-S twin.
  - `verifyLowS_sign`: the consensus check after low-S normalisation accepts
    the signature.
  - `verifyEncoded_sign`: the whole consensus check accepts any signature
    encoding whose lax parse is the produced pair (and which is strict DER
    when `strictDer` is set), under the uncompressed SEC1 encoding of `d·G`,
    for any 32-byte message hash.
  - `verifyEncoded_encode_sign_of_parseSec1`: the whole consensus check
    accepts the strict DER encoding `Der.encode r s` of the produced pair,
    with or without the BIP66 gate, under every key encoding that parses to
    `d·G`, for any 32-byte message hash. No hypothesis about the signature
    bytes remains.
  - `verifyEncoded_encode_sign_compressed`,
    `verifyEncoded_encode_sign_uncompressed`,
    `verifyEncoded_encode_sign_hybrid`: the same under the compressed,
    uncompressed and hybrid SEC1 encodings of `d·G`, for `d` in `[1, n-1]`.
-/

namespace BtcLean.Secp256k1.Ecdsa

open Point

/-- ECDSA signing with an explicit nonce: `R = k·G`, `r = x(R) mod n`,
`s = k⁻¹ (z + r·d) mod n`; `none` if `R` is the point at infinity or `r` or
`s` is zero. -/
def sign (d k z : Nat) : Option (Nat × Nat) :=
  match smul k generator with
  | infinity => none
  | affine x _ =>
    let r := x % groupOrder
    let s := scalarInv k * (z % groupOrder + r * d) % groupOrder
    if r = 0 ∨ s = 0 then none else some (r, s)

/-- For `0 < k < n`, `k · scalarInv k ≡ 1 (mod n)` as a `ZMod n` equation. -/
private theorem natCast_mul_scalarInv {k : Nat} (hk0 : 0 < k) (hkn : k < groupOrder) :
    (k : ZMod groupOrder) * (scalarInv k : ZMod groupOrder) = 1 := by
  have h := mul_scalarInv (a := k) (by rw [Nat.mod_eq_of_lt hkn]; omega)
  have : ((k * scalarInv k : Nat) : ZMod groupOrder) = ((1 : Nat) : ZMod groupOrder) := by
    rw [ZMod.natCast_eq_natCast_iff', h]
    decide
  simpa using this

/-- Verification accepts `(r, s)` on `z` under the public point `d·G`
whenever `r` and `s` lie in `[1, n-1]` and some nonce `k` has
`x(k·G) mod n = r` and `s·k ≡ z + r·d (mod n)`. -/
theorem verify_eq_true_of_mul_eq {d k z r s x y : Nat} (hr0 : 0 < r) (hrn : r < groupOrder)
    (hs0 : 0 < s) (hsn : s < groupOrder) (hR : smul k generator = affine x y)
    (hx : x % groupOrder = r) (hsk : s * k % groupOrder = (z + r * d) % groupOrder) :
    verify (smul d generator) z r s = true := by
  have hG := generator_onCurve
  have hsum : add (smul (z % groupOrder * scalarInv s % groupOrder) generator)
      (smul (r * scalarInv s % groupOrder) (smul d generator)) = smul k generator := by
    rw [← smul_mul hG, ← smul_add hG, ← smul_mod_groupOrder hG smul_groupOrder_generator,
      ← smul_mod_groupOrder hG smul_groupOrder_generator k]
    congr 1
    rw [← ZMod.natCast_eq_natCast_iff']
    have hw := natCast_mul_scalarInv hs0 hsn
    have hsk' : (s : ZMod groupOrder) * k = z + r * d := by
      have := (ZMod.natCast_eq_natCast_iff' (s * k) (z + r * d) groupOrder).2 hsk
      push_cast at this
      exact this
    push_cast [ZMod.natCast_mod]
    linear_combination (k : ZMod groupOrder) * hw - (scalarInv s : ZMod groupOrder) * hsk'
  simp only [verify, hr0, hrn, hs0, hsn, and_self, ite_true]
  rw [hsum, hR]
  simp [hx]

/-- Both components of a produced signature lie in `[1, n-1]`. -/
theorem sign_lt {d k z r s : Nat} (h : sign d k z = some (r, s)) :
    0 < r ∧ r < groupOrder ∧ 0 < s ∧ s < groupOrder := by
  have hn : 0 < groupOrder := by decide
  unfold sign at h
  split at h
  · simp at h
  · dsimp only at h
    split_ifs at h with hz
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    push Not at hz
    exact ⟨Nat.pos_of_ne_zero hz.1, Nat.mod_lt _ hn, Nat.pos_of_ne_zero hz.2, Nat.mod_lt _ hn⟩

/-- A produced signature satisfies the verification equation for its nonce:
`x(k·G) mod n = r` and `s·k ≡ z + r·d (mod n)`, for `0 < k < n`. -/
private theorem sign_spec {d k z r s : Nat} (hk0 : 0 < k) (hkn : k < groupOrder)
    (h : sign d k z = some (r, s)) :
    ∃ x y, smul k generator = affine x y ∧ x % groupOrder = r ∧
      s * k % groupOrder = (z + r * d) % groupOrder := by
  unfold sign at h
  split at h
  · simp at h
  · rename_i x y hR
    dsimp only at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨x, y, hR, rfl, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    have hk := natCast_mul_scalarInv hk0 hkn
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]
    linear_combination (↑z + ↑x * ↑d : ZMod groupOrder) * hk

/-- For a private key `d` and a nonce `k` in `[1, n-1]`, verification
accepts the signature `sign d k z` on `z` under the public point `d·G`. -/
theorem verify_sign {d k z r s : Nat} (hk0 : 0 < k) (hkn : k < groupOrder)
    (h : sign d k z = some (r, s)) : verify (smul d generator) z r s = true := by
  obtain ⟨hr0, hrn, hs0, hsn⟩ := sign_lt h
  obtain ⟨x, y, hR, hx, hsk⟩ := sign_spec hk0 hkn h
  exact verify_eq_true_of_mul_eq hr0 hrn hs0 hsn hR hx hsk

/-- For a nonce `k` in `[1, n-1]`, verification also accepts `(r, n - s)`
when `sign d k z = some (r, s)`: the twin signature made with the nonce
`n - k`. -/
theorem verify_sign_sub {d k z r s : Nat} (hk0 : 0 < k) (hkn : k < groupOrder)
    (h : sign d k z = some (r, s)) :
    verify (smul d generator) z r (groupOrder - s) = true := by
  obtain ⟨hr0, hrn, hs0, hsn⟩ := sign_lt h
  obtain ⟨x, y, hR, hx, hsk⟩ := sign_spec hk0 hkn h
  have hG := generator_onCurve
  have hR' : smul (groupOrder - k) generator = affine x (Field.neg y) := by
    have := smul_groupOrder_sub hG smul_groupOrder_generator hkn
    rw [Nat.mod_eq_of_lt (by omega : groupOrder - k < groupOrder), hR] at this
    exact this
  refine verify_eq_true_of_mul_eq hr0 hrn (by omega) (by omega) hR' hx ?_
  rw [← hsk, ← ZMod.natCast_eq_natCast_iff']
  push_cast [Nat.cast_sub hsn.le, Nat.cast_sub hkn.le, ZMod.natCast_self]
  ring

/-- For a nonce `k` in `[1, n-1]`, the consensus check after low-S
normalisation accepts the signature `sign d k z` under `d·G`. -/
theorem verifyLowS_sign {d k z r s : Nat} (hk0 : 0 < k) (hkn : k < groupOrder)
    (h : sign d k z = some (r, s)) : verifyLowS (smul d generator) z r s = true := by
  unfold verifyLowS normalizeS
  split_ifs
  · exact verify_sign_sub hk0 hkn h
  · exact verify_sign hk0 hkn h

/-- For a private key `d` and a nonce `k` in `[1, n-1]` with
`sign d k (natOfBytes msgHash) = some (r, s)`, the consensus check accepts,
under the uncompressed SEC1 encoding of `d·G`, every signature encoding whose
lax DER parse is `(r, s)` and which is strict DER if `strictDer` is set, on
any 32-byte message hash. -/
theorem verifyEncoded_sign {d k r s : Nat} {strictDer : Bool} {sig msgHash : List UInt8}
    (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k) (hkn : k < groupOrder)
    (hmsg : msgHash.length = 32) (h : sign d k (natOfBytes msgHash) = some (r, s))
    (hsig : Der.parseLax sig = some (r, s)) (hstrict : strictDer = true → Der.isStrict sig = true) :
    verifyEncoded strictDer (serializeUncompressed (smul d generator)) sig msgHash = true := by
  have hP := smul_onCurve generator_onCurve d
  have hne : smul d generator ≠ infinity := by
    rw [Ne, smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt hd0 hdn
  have hparse : parseSec1 (serializeUncompressed (smul d generator)) = some (smul d generator) := by
    generalize hQ : smul d generator = Q at hP hne
    cases Q with
    | infinity => exact absurd rfl hne
    | affine x y => exact parseSec1_serializeUncompressed hP
  rw [verifyEncoded_eq_verifyLowS, hparse, hsig]
  simp only [hmsg, beq_self_eq_true, Bool.true_and, verifyLowS_sign hk0 hkn h, Bool.and_true]
  cases strictDer
  · rfl
  · simp [hstrict rfl]

/-- For a nonce `k` in `[1, n-1]` with `sign d k (natOfBytes msgHash) = some (r, s)`,
the consensus check, with or without the BIP66 gate, accepts the strict DER
encoding `Der.encode r s` on any 32-byte message hash under every public-key
encoding that parses to `d·G`. -/
theorem verifyEncoded_encode_sign_of_parseSec1 {d k r s : Nat} {strictDer : Bool}
    {pubkey msgHash : List UInt8} (hk0 : 0 < k) (hkn : k < groupOrder)
    (hmsg : msgHash.length = 32) (h : sign d k (natOfBytes msgHash) = some (r, s))
    (hpk : parseSec1 pubkey = some (smul d generator)) :
    verifyEncoded strictDer pubkey (Der.encode r s) msgHash = true := by
  obtain ⟨-, hrn, -, hsn⟩ := sign_lt h
  rw [verifyEncoded_eq_verifyLowS, hpk, Der.parseLax_encode hrn hsn]
  simp only [hmsg, beq_self_eq_true, Bool.true_and, verifyLowS_sign hk0 hkn h, Bool.and_true]
  cases strictDer
  · rfl
  · simp [Der.isStrict_encode hrn hsn]

/-- For `d` in `[1, n-1]`, `d·G` is an affine point on the curve. -/
private theorem exists_smul_eq_affine {d : Nat} (hd0 : 0 < d) (hdn : d < groupOrder) :
    ∃ x y, smul d generator = affine x y ∧ (affine x y).OnCurve := by
  have hP := smul_onCurve generator_onCurve d
  have hne : smul d generator ≠ infinity := by
    rw [Ne, smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt hd0 hdn
  generalize hQ : smul d generator = Q at hP hne
  cases Q with
  | infinity => exact absurd rfl hne
  | affine x y => exact ⟨x, y, rfl, hP⟩

/-- For a private key `d` and a nonce `k` in `[1, n-1]` with
`sign d k (natOfBytes msgHash) = some (r, s)`, the consensus check, with or
without the BIP66 gate, accepts the strict DER encoding `Der.encode r s` on
any 32-byte message hash under the compressed SEC1 encoding of `d·G`. -/
theorem verifyEncoded_encode_sign_compressed {d k r s : Nat} {strictDer : Bool}
    {msgHash : List UInt8} (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hmsg : msgHash.length = 32)
    (h : sign d k (natOfBytes msgHash) = some (r, s)) :
    verifyEncoded strictDer (serializeCompressed (smul d generator)) (Der.encode r s) msgHash =
      true := by
  obtain ⟨x, y, hQ, hP⟩ := exists_smul_eq_affine hd0 hdn
  refine verifyEncoded_encode_sign_of_parseSec1 hk0 hkn hmsg h ?_
  rw [hQ]
  exact parseSec1_serializeCompressed hP

/-- For a private key `d` and a nonce `k` in `[1, n-1]` with
`sign d k (natOfBytes msgHash) = some (r, s)`, the consensus check, with or
without the BIP66 gate, accepts the strict DER encoding `Der.encode r s` on
any 32-byte message hash under the uncompressed SEC1 encoding of `d·G`. -/
theorem verifyEncoded_encode_sign_uncompressed {d k r s : Nat} {strictDer : Bool}
    {msgHash : List UInt8} (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hmsg : msgHash.length = 32)
    (h : sign d k (natOfBytes msgHash) = some (r, s)) :
    verifyEncoded strictDer (serializeUncompressed (smul d generator)) (Der.encode r s) msgHash =
      true := by
  obtain ⟨x, y, hQ, hP⟩ := exists_smul_eq_affine hd0 hdn
  refine verifyEncoded_encode_sign_of_parseSec1 hk0 hkn hmsg h ?_
  rw [hQ]
  exact parseSec1_serializeUncompressed hP

/-- For a private key `d` and a nonce `k` in `[1, n-1]` with
`sign d k (natOfBytes msgHash) = some (r, s)`, the consensus check, with or
without the BIP66 gate, accepts the strict DER encoding `Der.encode r s` on
any 32-byte message hash under the hybrid SEC1 encoding of `d·G`. -/
theorem verifyEncoded_encode_sign_hybrid {d k r s : Nat} {strictDer : Bool}
    {msgHash : List UInt8} (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hmsg : msgHash.length = 32)
    (h : sign d k (natOfBytes msgHash) = some (r, s)) :
    verifyEncoded strictDer (serializeHybrid (smul d generator)) (Der.encode r s) msgHash =
      true := by
  obtain ⟨x, y, hQ, hP⟩ := exists_smul_eq_affine hd0 hdn
  refine verifyEncoded_encode_sign_of_parseSec1 hk0 hkn hmsg h ?_
  rw [hQ]
  exact parseSec1_serializeHybrid hP

end BtcLean.Secp256k1.Ecdsa
