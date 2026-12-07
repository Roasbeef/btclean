import BtcLean.Crypto.Shrincs.Bytes
/-!
  # `base_2b`: a byte string as base-`2^b` digits

  The reference's `base_2b(x, b, out_len)` reads the leading `out_len * b`
  bits of `x` as `out_len` big-endian `b`-bit digits, treating missing
  trailing bits as zero. The reference writes the refill as a counted inner
  loop (`ceildiv(b - bits if b > bits else 0, 8)` bytes per digit) rather
  than FIPS 205's `while` loop; this transcription keeps that shape, with the
  outer loop recursing on the digits still to produce and the inner loop
  (`base2bRefill`) recursing on the bytes still to read. Python's
  `b - bits if b > bits else 0` is the truncated `Nat` subtraction `b - bits`.

  The reference's assertions `b >= 0` and `out_len >= 0` hold for every
  `Nat`.
-/

namespace BtcLean.Shrincs

/-- The inner loop of `base_2b`: shift `count` bytes of `x`, starting at
position `j`, into the accumulator `total`, reading a zero byte past the end
of `x`. -/
def base2bRefill (x : List UInt8) : (count j total : Nat) → Nat
  | 0, _, total => total
  | count + 1, j, total => base2bRefill x count (j + 1) (total * 256 + (x.getD j 0).toNat)

/-- The outer loop of `base_2b`: produce `remaining` more digits, given the
next byte position `j`, the number `bits` of unread bits held, and the
accumulator `total` holding them. -/
def base2bLoop (x : List UInt8) (b : Nat) : (remaining j bits total : Nat) → List Nat
  | 0, _, _, _ => []
  | remaining + 1, j, bits, total =>
    let count := ceilDiv (b - bits) 8
    let total := base2bRefill x count j total
    let bits := bits + 8 * count - b
    (total >>> bits) :: base2bLoop x b remaining (j + count) bits (total % 2 ^ bits)

/-- `base_2b(x, b, out_len)` of the reference: the first `out_len * b` bits
of `x` as `out_len` digits in `[0, 2 ^ b)`, most significant first, with the
bits past the end of `x` read as zero. -/
def base2b (x : List UInt8) (b outLen : Nat) : List Nat := base2bLoop x b outLen 0 0 0

end BtcLean.Shrincs
