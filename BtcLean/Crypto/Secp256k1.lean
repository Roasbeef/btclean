import BtcLean.Crypto.Secp256k1.Field
import BtcLean.Crypto.Secp256k1.Bytes
import BtcLean.Crypto.Secp256k1.Point
import BtcLean.Crypto.Secp256k1.PubKey
import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Crypto.Secp256k1.Schnorr
import BtcLean.Crypto.Secp256k1.Der
import BtcLean.Crypto.Secp256k1.Ecdsa
/-!
  # secp256k1 and BIP340 (umbrella)

  The executable specification of the secp256k1 curve and of BIP340 Schnorr
  verification, one concern per module:

  - `Field` — the constants `p`, `n`, `b = 7` and `𝔽ₚ` arithmetic on `Nat`.
  - `Bytes` — BIP340 `int`/`bytes`: big-endian byte strings as numbers.
  - `Point` — affine points with infinity, the group law, scalar multiplication.
  - `FieldInv` — the field inverse by the extended Euclidean algorithm, proved
    equal to the Fermat inverse and substituted for it in compiled code.
  - `Jacobian` — scalar multiplication in Jacobian coordinates, proved equal
    to `Point.smul` and substituted for it in compiled code.
  - `PubKey` — `liftX`, x-only keys, SEC1 compressed/uncompressed/hybrid keys.
  - `TaggedHash` — BIP340 tagged hashes over the repository's SHA-256.
  - `Schnorr` — BIP340 verification.

  The proofs about these definitions are separate modules, imported from
  `BtcLean` rather than here so that executable users do not load mathlib's
  elliptic-curve library (`FieldInv` and `Jacobian` are the exceptions: their
  equality proofs read the field as `ZMod p`, and `Point` and `PubKey`
  import them so that compiled code uses the faster forms): `PowMod`,
  `Lucas` and `Primality` (`p` and `n` are prime), `FieldBridge` (the
  field is `ZMod p`), `Weierstrass` and `GroupLaw` (the group law), and
  `Order` (`G` has order `n`).

  Checked claims: see each module's header.
-/
