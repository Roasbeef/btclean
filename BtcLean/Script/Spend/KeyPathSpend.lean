import BtcLean.Script.Spend.Properties
import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Taproot.TweakSign
import BtcLean.Crypto.Secp256k1.FieldBridge
import BtcLean.Crypto.Secp256k1.PowMod
import BtcLean.Crypto.Secp256k1.Der

/-!
  # Completeness of the Taproot key-path spend

  `Taproot.verify_signWithNonce_tweakSecKey` shows that a BIP340 signature
  made with BIP341's tweaked secret key verifies under the output key that
  `tweakPubKey` computes. This module composes that fact with the spend
  rule: a key-path spend signed that way passes `scriptCheck`, the
  per-input judgment that `connectBlockScriptsRule` applies to every input
  of every non-coinbase transaction of a block.

  Two facts connect the signature to the rule.

  * Bitcoin Core runs the scriptPubKey `OP_1 <q>` before it looks at the
    witness program, and requires the top of the resulting stack, the
    output key `q`, to be true as a stack element (`CastToBool`). The
    32-byte x-only encoding of an affine curve point is always true: a
    false 32-byte string reads as 0 or 128, and neither `0³ + 7` nor
    `128³ + 7` is a square modulo `p`, which Euler's criterion checks with
    `powModFuel`. So this side condition is proved, not assumed.
  * A BIP340 signature is 64 bytes, so it is a valid key-path witness
    element on its own (hash type `0x00`, SIGHASH_DEFAULT) and, with a
    non-zero hash-type byte appended, in its 65-byte form.

  Checked claims:
  * `castToBool_eq_false_imp`: a byte string that is false as a stack
    element reads, big-endian, as 0 or 128.
  * `castToBool_serializeXOnly`: the x-only encoding of an affine point on
    the curve is true as a stack element.
  * `signWithNonce_length`: a BIP340 signature is 64 bytes.
  * `verifyScript_keyPath_tweakSecKey`: under WITNESS and TAPROOT, with an
    empty scriptSig, a scriptPubKey `OP_1 <q>` for the tweaked output key
    `q`, and a one-element witness whose hash-type rule gives a hash type
    and a body that is the signature with the tweaked secret key on the
    BIP341 signature hash for that hash type, `verifyScript` succeeds.
  * `scriptCheck_keyPath_tweakSecKey`: the same spend, stated against
    `scriptCheck` for an input of a transaction and its coin list, passes.
  * `scriptCheck_keyPath_tweakSecKey_default`,
    `scriptCheck_keyPath_tweakSecKey_explicit`: the 64-byte form (the
    signature alone, SIGHASH_DEFAULT) and the 65-byte form (the signature
    followed by a non-zero hash-type byte) pass.
-/

namespace BtcLean.Script

open Secp256k1 Secp256k1.Point

/-! ## The output key is true as a stack element -/

/-- A byte string that is false as a stack element (`castToBool`) reads,
big-endian, as 0 or as 128 (negative zero). -/
theorem castToBool_eq_false_imp {bytes : List UInt8} (h : castToBool bytes = false) :
    natOfBytes bytes = 0 ∨ natOfBytes bytes = 128 := by
  induction bytes with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
    rw [Der.natOfBytes_cons]
    by_cases hb : b = 0
    · subst hb
      rw [castToBool_zero_cons] at h
      simpa using ih h
    · have hb' : (b == 0) = false := by simpa using hb
      simp only [castToBool, hb', Bool.false_eq_true, ite_false] at h
      split_ifs at h with hr
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact Or.inr rfl

/-- If `c ^ ((p - 1) / 2) mod p` is `p - 1` (Euler's criterion for a
non-residue), then no `y` has `y * y ≡ c (mod p)`. -/
private theorem not_sq_of_euler {c y : Nat}
    (he : powModFuel 256 c ((fieldPrime - 1) / 2) fieldPrime = fieldPrime - 1)
    (hy : y * y % fieldPrime = c % fieldPrime) : False := by
  have hpow : (c : ZMod fieldPrime) ^ ((fieldPrime - 1) / 2) = ((fieldPrime - 1 : Nat) :
      ZMod fieldPrime) := by
    rw [powModFuel_eq _ _ (by decide)] at he
    have h := congrArg (fun n : Nat => (n : ZMod fieldPrime)) he
    simpa only [ZMod.natCast_mod, Nat.cast_pow] using h
  have hsq : (y : ZMod fieldPrime) * y = c := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hy
  have hne : ((fieldPrime - 1 : Nat) : ZMod fieldPrime) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by decide)
  have hne1 : ((fieldPrime - 1 : Nat) : ZMod fieldPrime) ≠ 1 := by
    intro h
    have h' := (ZMod.natCast_eq_natCast_iff' (fieldPrime - 1) 1 fieldPrime).mp
      (h.trans Nat.cast_one.symm)
    exact absurd h' (by decide)
  rcases eq_or_ne (y : ZMod fieldPrime) 0 with hy0 | hy0
  · rw [← hsq, hy0, zero_mul, zero_pow (by decide)] at hpow
    exact hne hpow.symm
  · rw [← hsq, ← pow_two, ← pow_mul,
      show 2 * ((fieldPrime - 1) / 2) = fieldPrime - 1 by decide,
      ZMod.pow_card_sub_one_eq_one hy0] at hpow
    exact hne1 hpow.symm

/-- The x-only encoding of an affine point on the curve is true as a stack
element: secp256k1 has no point with `x = 0` or `x = 128`. -/
theorem castToBool_serializeXOnly {x y : Nat} (h : (affine x y).OnCurve) :
    castToBool (serializeXOnly (affine x y)) = true := by
  obtain ⟨hx, -, hcurve⟩ := h
  by_contra hfalse
  have hread := castToBool_eq_false_imp (Bool.eq_false_iff.mpr hfalse)
  change natOfBytes (bytesOfNat 32 x) = 0 ∨ natOfBytes (bytesOfNat 32 x) = 128 at hread
  rw [natOfBytes_bytesOfNat (lt_trans hx (by decide))] at hread
  rcases hread with rfl | rfl
  · exact not_sq_of_euler (c := 0 * 0 * 0 + curveB) (by decide +kernel) hcurve
  · exact not_sq_of_euler (c := 128 * 128 * 128 + curveB) (by decide +kernel) hcurve

/-- The output key that `tweakPubKey` gives for the internal key `d'⋅G`, with
`d'` in `[1, n-1]`, is 32 bytes long and true as a stack element. -/
theorem tweakPubKey_length_castToBool {d' : Nat} {merkleRoot : List UInt8} {odd : Bool}
    {q : List UInt8} (hd0 : 0 < d') (hdn : d' < groupOrder)
    (h : Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q)) :
    q.length = 32 ∧ castToBool q = true := by
  obtain ⟨hq, hk0, hkn⟩ := Taproot.tweakPubKey_eq_serializeXOnly_tweakSecKey hd0 hdn h
  subst hq
  generalize hk : Taproot.tweakSecKey d' merkleRoot = k at hk0 hkn
  have hon := smul_onCurve generator_onCurve k
  have hne : smul k generator ≠ infinity := by
    rw [Ne, smul_generator_eq_infinity_iff]
    exact Nat.not_dvd_of_pos_of_lt hk0 hkn
  generalize smul k generator = P at hon hne
  cases P with
  | infinity => exact absurd rfl hne
  | affine x y => exact ⟨bytesOfNat_length _ _, castToBool_serializeXOnly hon⟩

/-! ## Signature length -/

/-- A BIP340 signature, when signing succeeds, is 64 bytes long. -/
theorem signWithNonce_length {d' k : Nat} {msg sig : List UInt8}
    (h : Schnorr.signWithNonce d' k msg = some sig) : sig.length = 64 := by
  unfold Schnorr.signWithNonce at h
  split_ifs at h
  cases h
  generalize smul k generator = R
  cases R <;> simp [serializeXOnly]

/-! ## The spend -/

/-- Under WITNESS and TAPROOT, take an internal secret key `d'` in `[1, n-1]`
whose x-only public key `tweakPubKey` turns into the output key `q` for
`merkleRoot`. Spending the scriptPubKey `OP_1 <q>` with an empty scriptSig
and the one-element witness `[element]` succeeds when the BIP341 hash-type
rule splits `element` into `hashType` and `sig`, the BIP341 signature hash
of the input for `hashType` (no annex, no script-path extension) is
`sighash`, and `sig` is the BIP340 signature of `sighash` with the tweaked
secret key `tweakSecKey d' merkleRoot`. -/
theorem verifyScript_keyPath_tweakSecKey {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (ctx : SpendContext) {d' k : Nat}
    {merkleRoot : List UInt8} {odd : Bool} {q : List UInt8} {hashType : UInt8}
    {element sig : List UInt8} {sighash : Hash256} (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none none =
      some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    verifyScript flags ctx [] (0x51 :: 0x20 :: q) [element] = .ok () := by
  obtain ⟨hlen, htrue⟩ := tweakPubKey_length_castToBool hd0 hdn htweak
  rw [verifyScript_eq_verifyTaproot hwitness htaproot ctx hlen htrue]
  have hannex : Taproot.annex? [element] = none :=
    Taproot.annex?_eq_none_of_length_lt_two (by simp)
  have hstrip : Taproot.stripAnnex [element] = [element] := by
    simp [Taproot.stripAnnex, hannex]
  simp only [verifyTaproot, hstrip, hannex, List.reverse_singleton]
  rw [SpendContext.checkSchnorrSignature_eq_ok_iff]
  exact ⟨hashType, sig, sighash, hsplit, hsighash,
    Taproot.verify_signWithNonce_tweakSecKey hd0 hdn htweak hsig⟩

/-- Under WITNESS and TAPROOT, input `i` of `tx`, spending coin `i` of the
coin list `coins` (one coin per input), passes `scriptCheck` when: the
input's scriptSig is empty; the coin's scriptPubKey is `OP_1 <q>`, where `q`
is the output key `tweakPubKey` gives for the internal key `d'⋅G` (with `d'`
in `[1, n-1]`) and `merkleRoot`; the input's witness is the single element
`element`, which the BIP341 hash-type rule splits into `hashType` and
`sig`; the BIP341 signature hash of the input for `hashType`, over the
coins' outputs and with no annex, is `sighash`; and `sig` is the BIP340
signature of `sighash` with the tweaked secret key
`tweakSecKey d' merkleRoot`. -/
theorem scriptCheck_keyPath_tweakSecKey {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d' k : Nat} {merkleRoot : List UInt8} {odd : Bool}
    {q : List UInt8} {hashType : UInt8} {element sig : List UInt8} {sighash : Hash256}
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = [element])
    (hsplit : SpendContext.schnorrHashType element = some (hashType, sig))
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType none none = some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitnessStack,
    verifyScript_keyPath_tweakSecKey hwitness htaproot ⟨coins.map Coin.output, i, tx⟩ hd0 hdn
      htweak hsplit hsighash hsig]
  rfl

/-- The 64-byte form: with the witness holding only the BIP340 signature of
the SIGHASH_DEFAULT (hash type `0x00`) signature hash, made with the tweaked
secret key, the key-path spend passes `scriptCheck`. -/
theorem scriptCheck_keyPath_tweakSecKey_default {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {d' k : Nat} {merkleRoot : List UInt8}
    {odd : Bool} {q sig : List UInt8} {sighash : Hash256}
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = [sig])
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i 0 none none = some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_keyPath_tweakSecKey hwitness htaproot hd0 hdn htweak hlen hinput hscriptSig hcoin
    hscriptPubKey hwitnessStack (by simp [SpendContext.schnorrHashType, signWithNonce_length hsig])
    hsighash hsig

/-- The 65-byte form: with the witness holding the BIP340 signature of the
signature hash for a non-zero hash type `hashType`, made with the tweaked
secret key, followed by the byte `hashType`, the key-path spend passes
`scriptCheck`. -/
theorem scriptCheck_keyPath_tweakSecKey_explicit {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {d' k : Nat} {merkleRoot : List UInt8}
    {odd : Bool} {q sig : List UInt8} {hashType : UInt8} {sighash : Hash256}
    (hd0 : 0 < d') (hdn : d' < groupOrder)
    (htweak :
      Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hscriptSig : input.scriptSig.code.val = [])
    (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q)
    (hwitnessStack : tx.inputWitness i = [sig ++ [hashType]]) (hhashType : hashType ≠ 0)
    (hsighash : Sighash.taproot (coins.map Coin.output) tx i hashType none none = some sighash)
    (hsig : Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes =
      some sig) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_keyPath_tweakSecKey hwitness htaproot hd0 hdn htweak hlen hinput hscriptSig hcoin
    hscriptPubKey hwitnessStack
    (by simp [SpendContext.schnorrHashType, signWithNonce_length hsig, hhashType]) hsighash hsig

end BtcLean.Script
