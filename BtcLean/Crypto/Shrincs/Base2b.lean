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

  Checked claims:
  - `base2b_length`: `base2b x b outLen` has exactly `outLen` digits.
  - `base2b_lt`: every digit is below `2 ^ b`.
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

/-- The digit loop produces one digit per remaining step. -/
theorem base2bLoop_length (x : List UInt8) (b remaining j bits total : Nat) :
    (base2bLoop x b remaining j bits total).length = remaining := by
  induction remaining generalizing j bits total with
  | zero => rfl
  | succ n ih => simp [base2bLoop, ih]

/-- `base2b x b outLen` has exactly `outLen` digits. -/
theorem base2b_length (x : List UInt8) (b outLen : Nat) : (base2b x b outLen).length = outLen :=
  base2bLoop_length ..

/-- Shifting `count` bytes into an accumulator below `2 ^ k` leaves it below
`2 ^ (k + 8 * count)`. -/
theorem base2bRefill_lt (x : List UInt8) (count j total k : Nat) (h : total < 2 ^ k) :
    base2bRefill x count j total < 2 ^ (k + 8 * count) := by
  induction count generalizing j total k with
  | zero => simpa [base2bRefill] using h
  | succ c ih =>
    simp only [base2bRefill]
    have hb := (x.getD j 0).toNat_lt
    have : total * 256 + (x.getD j 0).toNat < 2 ^ (k + 8) := by
      rw [Nat.pow_add, show (2 : Nat) ^ 8 = 256 by rfl]; omega
    have := ih (j + 1) _ (k + 8) this
    rwa [show k + 8 + 8 * c = k + 8 * (c + 1) by ring] at this

/-- When the accumulator holds fewer than `bits` bits, every digit the loop
produces is below `2 ^ b`. -/
theorem base2bLoop_lt (x : List UInt8) (b remaining j bits total : Nat) (h : total < 2 ^ bits) :
    ∀ d ∈ base2bLoop x b remaining j bits total, d < 2 ^ b := by
  induction remaining generalizing j bits total with
  | zero => simp [base2bLoop]
  | succ n ih =>
    intro d hd
    simp only [base2bLoop, List.mem_cons] at hd
    have hc : b ≤ bits + 8 * ceilDiv (b - bits) 8 := by unfold ceilDiv; omega
    have href := base2bRefill_lt x (ceilDiv (b - bits) 8) j total bits h
    rcases hd with hd | hd
    · subst hd
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      rwa [show b + (bits + 8 * ceilDiv (b - bits) 8 - b) = bits + 8 * ceilDiv (b - bits) 8 by
        omega]
    · exact ih _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) d hd

/-- Every digit of `base2b x b outLen` is below `2 ^ b`. -/
theorem base2b_lt (x : List UInt8) (b outLen : Nat) : ∀ d ∈ base2b x b outLen, d < 2 ^ b :=
  base2bLoop_lt x b outLen 0 0 0 (by simp)

/-- Every digit read with `getD i 0` from `base2b x b outLen` is below `2 ^ b`. -/
theorem base2b_getD_lt (x : List UInt8) (b outLen i : Nat) :
    (base2b x b outLen).getD i 0 < 2 ^ b := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (base2b x b outLen)[i]? with
  | none => simp
  | some d => simpa using base2b_lt x b outLen d (List.mem_of_getElem? h)

end BtcLean.Shrincs
