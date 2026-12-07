import BtcLean.Crypto.Sha256
/-!
  # HMAC-SHA256 for keys of at most one block

  HMAC (RFC 2104) instantiated with the computable `Sha256.sha256`, written
  the way the SHRINCS reference (`hmac_sha256` in `impl/shrincs.py`) writes
  it: the key is padded with zero bytes to the 64-byte block, XORed with the
  inner and outer pads, and the two hashes are chained.

  The reference accepts keys of at most 64 bytes and never hashes a longer
  key first, so this function does not either. For a key longer than 64 bytes
  the reference fails an assertion; here the pad length is `0` and the XOR
  stops at the shorter operand, so the result is HMAC of the key's first 64
  bytes. No caller passes such a key: SHRINCS calls it with 16- and 64-byte
  keys only. The RFC 4231 known-answer tests whose keys fit (cases 1 to 5)
  run in `Tests/Shrincs.lean`.

  Checked claims:
  - `hmacSha256_length`: an HMAC-SHA256 tag is exactly 32 bytes.
-/

namespace BtcLean.HmacSha256

/-- The keyed hash `hmac_sha256(key, message)` of the SHRINCS reference: the
key padded with zero bytes to 64 bytes, XORed with `0x36` bytes and prefixed
to the message for the inner hash, then XORed with `0x5C` bytes and prefixed
to the inner digest for the outer hash. Defined for keys of at most 64
bytes. -/
def hmacSha256 (key message : List UInt8) : List UInt8 :=
  let paddedKey := key ++ List.replicate (64 - key.length) 0
  let inner := Sha256.sha256 (List.zipWith (· ^^^ ·) paddedKey (List.replicate 64 0x36) ++ message)
  Sha256.sha256 (List.zipWith (· ^^^ ·) paddedKey (List.replicate 64 0x5C) ++ inner)

/-- An HMAC-SHA256 tag is exactly 32 bytes, whatever the key and message. -/
theorem hmacSha256_length (key message : List UInt8) : (hmacSha256 key message).length = 32 :=
  Sha256.sha256_length _

end BtcLean.HmacSha256
