import BtcLean.Crypto.Secp256k1.EcdsaSign
import BtcLean.Crypto.Secp256k1.SchnorrSign
import BtcLean.Script.Taproot.TweakSign
import Tests.Secp256k1
/-!
  # Sign-then-verify vectors for ECDSA and BIP340

  Concrete evidence beside the completeness theorems of
  `Secp256k1/EcdsaSign.lean` and `Secp256k1/SchnorrSign.lean`: the signing
  specifications reproduce published signatures, and verification accepts
  them.

  - **BIP340.** Vectors 0 to 3 of `bip-0340/test-vectors.csv` publish the
    secret key and the auxiliary random data. `Schnorr.sign` must produce
    exactly the published signature, and `Schnorr.verify` must accept it.
    The public keys and signatures are the ones `Tests/Secp256k1.lean`
    already transcribes; the auxiliary data are written below. Among these
    four rows both parities of `y` occur for the public point `d'⋅G` and for
    the nonce point `k'⋅G`, so both arms of the even-`y` negation run.
  - **ECDSA.** RFC 6979 publishes no secp256k1 vectors; the widely used
    secp256k1/SHA-256 vectors of the Trezor and bitcoinjs test suites
    publish the RFC 6979 nonce and the low-S signature; the two rows below
    (private key `1`) are transcribed from them. The file computes
    the nonce by RFC 6979 (HMAC-SHA-256 over the repository's SHA-256),
    checks it against the published nonce, signs with `Ecdsa.sign`, checks
    the low-S form of the result against the published signature, and
    checks that `verify` and `verifyLowS` accept it under `d⋅G`.
  - **Taproot key path.** For a few internal secret keys and merkle roots
    (the empty root and a 32-byte one), a BIP340 signature made with
    `tweakSecKey` verifies under the output key `tweakPubKey` computes.
    These are self-consistency checks, not published vectors.

  Each `#guard` runs at build time.
-/

namespace Tests.SignVerify

open BtcLean.Secp256k1 BtcLean.Secp256k1.Point Tests.Secp256k1

set_option linter.hashCommand false

/-! ## HMAC-SHA-256 and RFC 6979 nonces -/

/-- HMAC-SHA-256 (RFC 2104) with a key of at most 64 bytes. -/
def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let block := key ++ List.replicate (64 - key.length) 0
  let inner := BtcLean.Sha256.sha256 (block.map (· ^^^ 0x36) ++ msg)
  BtcLean.Sha256.sha256 (block.map (· ^^^ 0x5c) ++ inner)

-- RFC 4231 test case 2.
#guard hmacSha256 "Jefe".toUTF8.toList "what do ya want for nothing?".toUTF8.toList ==
  (hexBytes? "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843").get!

/-- The candidate loop of RFC 6979 §3.2 step h, with at most `fuel`
candidates. -/
def rfc6979Loop : Nat → List UInt8 → List UInt8 → Option Nat
  | 0, _, _ => none
  | fuel + 1, K, V =>
    let V := hmacSha256 K V
    let k := natOfBytes V
    if 0 < k ∧ k < groupOrder then some k
    else
      let K := hmacSha256 K (V ++ [0])
      rfc6979Loop fuel K (hmacSha256 K V)

/-- The RFC 6979 nonce for secp256k1 and SHA-256, for the private key `d`
and the message hash `h1` (32 bytes). -/
def rfc6979Nonce (d : Nat) (h1 : List UInt8) : Option Nat :=
  let x := bytesOfNat 32 d
  let h := bytesOfNat 32 (natOfBytes h1 % groupOrder)
  let V := List.replicate 32 (0x01 : UInt8)
  let K := List.replicate 32 (0x00 : UInt8)
  let K := hmacSha256 K (V ++ [0x00] ++ x ++ h)
  let V := hmacSha256 K V
  let K := hmacSha256 K (V ++ [0x01] ++ x ++ h)
  let V := hmacSha256 K V
  rfc6979Loop 4 K V

/-! ## ECDSA vectors -/

/-- One deterministic ECDSA vector: private key, message text, the published
RFC 6979 nonce and the published low-S signature. -/
structure EcdsaVector where
  /-- The private key. -/
  privateKey : Nat
  /-- The message, hashed once with SHA-256. -/
  message : String
  /-- The published RFC 6979 nonce. -/
  nonce : Nat
  /-- The published `r`. -/
  r : Nat
  /-- The published low-S `s`. -/
  s : Nat

/-- The vector's nonce matches RFC 6979, signing with it gives the published
signature in low-S form, and verification accepts the produced signature
both as produced and after low-S normalisation. -/
def EcdsaVector.check (v : EcdsaVector) : Bool :=
  let z := natOfBytes (BtcLean.Sha256.sha256 v.message.toUTF8.toList)
  let P := smul v.privateKey generator
  rfc6979Nonce v.privateKey (BtcLean.Sha256.sha256 v.message.toUTF8.toList) == some v.nonce &&
    match Ecdsa.sign v.privateKey v.nonce z with
    | none => false
    | some (r, s) =>
      r == v.r && Ecdsa.normalizeS s == v.s &&
        Ecdsa.verify P z r s && Ecdsa.verify P z r (groupOrder - s) &&
        Ecdsa.verifyLowS P z r s

/-- Private key `1`, "Satoshi Nakamoto". -/
def ecdsaVector0 : EcdsaVector where
  privateKey := 1
  message := "Satoshi Nakamoto"
  nonce := 0x8F8A276C19F4149656B280621E358CCE24F5F52542772691EE69063B74F15D15
  r := 0x934b1ea10a4b3c1757e2b0c017d0b6143ce3c9a7e6a4a49860d7a6ab210ee3d8
  s := 0x2442ce9d2b916064108014783e923ec36b49743e2ffa1c4496f01a512aafd9e5

/-- Private key `1`, a longer message. -/
def ecdsaVector1 : EcdsaVector where
  privateKey := 1
  message := "All those moments will be lost in time, like tears in rain. Time to die..."
  nonce := 0x38AA22D72376B4DBC472E06C3BA403EE0A394DA63FC58D88686C611ABA98D6B3
  r := 0x8600dbd41e348fe5c9465ab92d23e3db8b98b873beecd930736488696438cb6b
  s := 0x547fe64427496db33bf66019dacbf0039c04199abb0122918601db38a72cfc21

#guard ecdsaVector0.check
#guard ecdsaVector1.check

/-! ## BIP340 vectors -/

/-- The published auxiliary random data of BIP340 vectors 0 to 3. -/
def schnorrAux : List (SchnorrVector × String) :=
  [(vector0, "0000000000000000000000000000000000000000000000000000000000000000"),
   (vector1, "0000000000000000000000000000000000000000000000000000000000000001"),
   (vector2, "C87AA53824B4D7AE2EB035A2B5BBBCCC080E76CDC6D1692C4B0B62D798E6D906"),
   (vector3, "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF")]

/-- Signing the vector's message with its secret key and auxiliary data
gives the published signature, and verification under the published key
accepts it. -/
def schnorrSignChecks (v : SchnorrVector) (aux : String) : Bool :=
  match hexBytes? v.secretKey, hexBytes? aux, hexBytes? v.message, hexBytes? v.signature,
      hexBytes? v.publicKey with
  | some sk, some a, some msg, some sig, some pk =>
    Schnorr.sign sk a msg == some sig && Schnorr.verify pk msg sig
  | _, _, _, _, _ => false

#guard schnorrAux.all fun (v, aux) => schnorrSignChecks v aux

/-- Whether the public point `d'⋅G` of a vector has even `y`. -/
def publicPointEven (v : SchnorrVector) : Bool :=
  match hexBytes? v.secretKey with
  | some sk => decide (smul (natOfBytes sk) generator).HasEvenY
  | none => false

/-- Whether the nonce point `k'⋅G` of a vector has even `y`, with `k'` the
BIP340 nonce derived from the vector's secret key, auxiliary data and
message. The derivation copies the one in `Schnorr.sign` and must be kept in
step with it. -/
def noncePointEven (v : SchnorrVector) (aux : String) : Bool :=
  match hexBytes? v.secretKey, hexBytes? aux, hexBytes? v.message with
  | some sk, some a, some msg =>
    let d' := natOfBytes sk
    let t := List.zipWith (· ^^^ ·) (bytesOfNat 32 (Schnorr.evenScalar d'))
      (taggedHash "BIP0340/aux" a)
    let k' := natOfBytes (taggedHash "BIP0340/nonce"
      (t ++ serializeXOnly (smul d' generator) ++ msg)) % groupOrder
    decide (smul k' generator).HasEvenY
  | _, _, _ => false

-- Both parities occur among the four public points and the four nonce points.
#guard (schnorrAux.map fun (v, _) => publicPointEven v).contains true
#guard (schnorrAux.map fun (v, _) => publicPointEven v).contains false
#guard (schnorrAux.map fun (v, aux) => noncePointEven v aux).contains true
#guard (schnorrAux.map fun (v, aux) => noncePointEven v aux).contains false

/-! ## Taproot key path -/

/-- Signing `msg` with the tweaked secret key of `d'` towards `root`, with
the nonce `k`, gives a signature that verifies under the output key that
`tweakPubKey` computes from the x-only encoding of `d'⋅G`. -/
def keyPathChecks (d' k : Nat) (root msg : List UInt8) : Bool :=
  match BtcLean.Script.Taproot.tweakPubKey (serializeXOnly (smul d' generator)) root,
      Schnorr.signWithNonce (BtcLean.Script.Taproot.tweakSecKey d' root) k msg with
  | some (_, q), some sig => Schnorr.verify q msg sig
  | _, _ => false

#guard keyPathChecks 3 7 [] (List.replicate 32 0)
#guard keyPathChecks 3 7 (List.replicate 32 0xab) (List.replicate 32 1)
#guard keyPathChecks (groupOrder - 1) 12345 (List.range 32 |>.map UInt8.ofNat) []
#guard keyPathChecks 0xB7E151628AED2A6ABF7158809CF4F3C762E7160F38B4DA56A784D9045190CFEF
  (groupOrder - 2) [] (List.replicate 32 0xff)

/-- Signing with an explicit nonce outside `[1, n-1]` fails. -/
example : Schnorr.signWithNonce 1 0 [] = none := by decide
example : Schnorr.signWithNonce 1 groupOrder [] = none := by decide

end Tests.SignVerify
