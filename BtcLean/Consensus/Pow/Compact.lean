import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
/-!
  # The compact target encoding

  A block header carries its proof-of-work target as a 32-bit compact
  encoding (`nBits`): an exponent byte and a 23-bit mantissa, with bit
  `0x00800000` a sign bit. This module transcribes Bitcoin Core v28.0's two
  conversions between that encoding and a 256-bit number.

  `setCompact` is `arith_uint256::SetCompact` (`src/arith_uint256.cpp:175-193`).
  It reads the exponent `nSize = nCompact >> 24` and the word
  `nWord = nCompact & 0x007fffff`. For `nSize ≤ 3` it shifts the word right by
  `8 * (3 - nSize)` bits; otherwise it shifts the word left by
  `8 * (nSize - 3)` bits inside a 256-bit number, so bits shifted past bit 255
  are lost. `setCompact` keeps that loss as a reduction modulo `2 ^ 256`. The
  two flags Core reports beside the value are `compactNegative` (the shifted
  word is nonzero and the sign bit is set) and `compactOverflow` (the shifted
  word is nonzero and `nSize > 34`, or `nWord > 0xff` and `nSize > 33`, or
  `nWord > 0xffff` and `nSize > 32`). Both flags read the word after the right
  shift of the `nSize ≤ 3` branch, as Core does: `0x01803456` decodes to zero
  and is not negative.

  `getCompact` is `arith_uint256::GetCompact` (`src/arith_uint256.cpp:195-216`).
  It takes `nSize = (bits() + 7) / 8`, the byte length of the number
  (`byteLength`, with `bits()` being `Nat.size`), and the top three bytes as
  the mantissa (`rawMantissa`). If that mantissa has bit `0x00800000` set, it
  divides the mantissa by 256 and adds one to the exponent, so the result
  never sets the sign bit unless `negative` asks for it. The model takes a
  natural number and is Core's function on inputs below `2 ^ 256`, the only
  inputs a 256-bit number has; every theorem below assumes that bound.
  Core assembles the word with bitwise OR; the parts occupy disjoint bits
  (the mantissa is below `2 ^ 23`, proved as `encodedMantissa_lt`), so the
  model adds them.

  Encoding loses precision: `getCompact` keeps the top 16 to 23 significant
  bits and drops the bytes below them. The theorems state exactly what is
  lost.

  Checked claims:

  * `setCompact_lt`: a decoded target is below `2 ^ 256`.
  * `setCompact_add_one_lt`: a decoded target plus one is below `2 ^ 256`, so
    Core's `bnTarget + 1` in `GetBlockProof` never wraps.
  * `compactSize_getCompact`, `compactWord_getCompact`: the exponent and word
    fields of an encoding `getCompact` produces.
  * `setCompact_getCompact`: decoding the encoding of `t` gives `t` with its
    low `compactSize (getCompact t) - 3` bytes cleared.
  * `setCompact_getCompact_le`, `lt_setCompact_getCompact_add`: the decoded
    value is at most `t` and more than `t - 256 ^ (compactSize (getCompact t) - 3)`.
  * `mul_le_setCompact_getCompact`: the decoded value is at least
    `2 ^ 15 / (2 ^ 15 + 1)` of `t`.
  * `getCompact_setCompact_getCompact`: encoding the decoded value of an
    encoding `getCompact` produced gives that encoding back.
  * `encodedSize_mono`: a larger number has no smaller `getCompact` exponent.
  * `mul_two_lt_pow_encodedSize`: twice a number is below 256 to the power of
    its `getCompact` exponent.
  * `setCompact_getCompact_mono`: encoding and then decoding is monotone on
    numbers below `2 ^ 256`.
  * `setCompact_getCompact_setCompact`: encoding a decoded target and
    decoding it again gives the same target, for every compact value,
    whatever its sign bit and overflow flag. A decoded target is a word
    below `2 ^ 23` shifted left by whole bytes (and reduced modulo
    `2 ^ 256`), so the bytes `getCompact` clears are already zero
    (`setCompact_getCompact_of_dvd`).
  * `setCompact_le_setCompact_getCompact`: a decoded target at most `x` is
    at most the decoded encoding of `x`. This is the fact Core's
    `PermittedDifficultyTransition` relies on when it rounds its bounds
    through the compact encoding before comparing.
  * `compactNegative_getCompact`, `compactOverflow_getCompact`: neither flag is
    set on an encoding `getCompact` produces.
-/

namespace BtcLean.Consensus.Pow

/-! ## Decoding: `SetCompact` -/

/-- The exponent byte of a compact encoding, Core's `nSize = nCompact >> 24`. -/
def compactSize (nBits : UInt32) : Nat := nBits.toNat / 2 ^ 24

/-- The mantissa word of a compact encoding as `SetCompact` uses it:
`nCompact & 0x007fffff`, shifted right by `8 * (3 - nSize)` bits when
`nSize ≤ 3`. -/
def compactWord (nBits : UInt32) : Nat :=
  if compactSize nBits ≤ 3 then nBits.toNat % 2 ^ 23 / 256 ^ (3 - compactSize nBits)
  else nBits.toNat % 2 ^ 23

/-- The 256-bit number a compact encoding decodes to (`SetCompact`): the word
itself when `nSize ≤ 3`, and otherwise the word shifted left by
`8 * (nSize - 3)` bits, reduced modulo `2 ^ 256` as Core's 256-bit shift
drops the high bits. The sign bit does not enter the value. -/
def setCompact (nBits : UInt32) : Nat :=
  if compactSize nBits ≤ 3 then compactWord nBits
  else compactWord nBits * 256 ^ (compactSize nBits - 3) % 2 ^ 256

/-- `SetCompact`'s negative flag: the word is nonzero and the sign bit
`0x00800000` is set. -/
def compactNegative (nBits : UInt32) : Bool :=
  compactWord nBits ≠ 0 && nBits.toNat / 2 ^ 23 % 2 = 1

/-- `SetCompact`'s overflow flag: the word is nonzero and the value does not
fit in 256 bits, tested as Core tests it: `nSize > 34`, or `nWord > 0xff`
and `nSize > 33`, or `nWord > 0xffff` and `nSize > 32`. -/
def compactOverflow (nBits : UInt32) : Bool :=
  compactWord nBits ≠ 0 &&
    (34 < compactSize nBits || (0xff < compactWord nBits && 33 < compactSize nBits) ||
      (0xffff < compactWord nBits && 32 < compactSize nBits))

/-- A decoded target is below `2 ^ 256`. -/
theorem setCompact_lt (nBits : UInt32) : setCompact nBits < 2 ^ 256 := by
  unfold setCompact
  split_ifs with h
  · have hw : compactWord nBits < 2 ^ 23 := by
      unfold compactWord
      rw [ite_eq_left h]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by norm_num))
    exact lt_trans hw (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

/-- A decoded target plus one is below `2 ^ 256`: a decoded value is either
below `2 ^ 23` or a multiple of 256, so it is never `2 ^ 256 - 1`. -/
theorem setCompact_add_one_lt (nBits : UInt32) : setCompact nBits + 1 < 2 ^ 256 := by
  unfold setCompact
  split_ifs with h
  · have hw : compactWord nBits < 2 ^ 23 := by
      unfold compactWord
      rw [ite_eq_left h]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by norm_num))
    have : (2 : Nat) ^ 23 + 1 < 2 ^ 256 := by norm_num
    omega
  · obtain ⟨k, hk⟩ : ∃ k, compactSize nBits - 3 = k + 1 := ⟨compactSize nBits - 4, by omega⟩
    rw [hk, pow_succ, ← mul_assoc]
    have h256 : (2 : Nat) ^ 256 = 2 ^ 248 * 256 := by norm_num
    rw [h256, Nat.mul_mod_mul_right]
    have := Nat.mod_lt (compactWord nBits * 256 ^ k) (show 0 < 2 ^ 248 by positivity)
    omega

/-! ## Encoding: `GetCompact` -/

/-- The byte length of a number, Core's `nSize = (bits() + 7) / 8`, where
`bits()` is the position of the highest set bit plus one (`Nat.size`). -/
def byteLength (t : Nat) : Nat := (Nat.size t + 7) / 8

/-- The top three bytes of a number as `GetCompact` first reads them: the
number shifted left by `8 * (3 - nSize)` bits when `nSize ≤ 3`, and shifted
right by `8 * (nSize - 3)` bits otherwise. -/
def rawMantissa (t : Nat) : Nat :=
  if byteLength t ≤ 3 then t * 256 ^ (3 - byteLength t) else t / 256 ^ (byteLength t - 3)

/-- The exponent `GetCompact` writes: the byte length, plus one when the raw
mantissa has bit `0x00800000` set. -/
def encodedSize (t : Nat) : Nat :=
  if 2 ^ 23 ≤ rawMantissa t then byteLength t + 1 else byteLength t

/-- The mantissa `GetCompact` writes: the raw mantissa, divided by 256 when it
has bit `0x00800000` set. -/
def encodedMantissa (t : Nat) : Nat :=
  if 2 ^ 23 ≤ rawMantissa t then rawMantissa t / 256 else rawMantissa t

/-- The compact encoding of a number (`GetCompact`): the exponent in the top
byte and the mantissa below it, with the sign bit set when `negative` is set
and the mantissa is nonzero. Core's function on numbers below `2 ^ 256`. -/
def getCompact (t : Nat) (negative : Bool := false) : UInt32 :=
  UInt32.ofNat (encodedSize t * 2 ^ 24 + encodedMantissa t +
    if negative && encodedMantissa t ≠ 0 then 2 ^ 23 else 0)

/-! ## Byte length -/

private theorem pow256 (b : Nat) : (256 : Nat) ^ b = 2 ^ (8 * b) := by
  rw [pow_mul]; norm_num

/-- A number is below 256 to the power of its byte length. -/
theorem lt_pow_byteLength (t : Nat) : t < 256 ^ byteLength t := by
  rw [pow256]
  exact lt_of_lt_of_le (Nat.lt_size_self t)
    (Nat.pow_le_pow_right (by norm_num) (by unfold byteLength; omega))

/-- A positive number is at least 256 to the power of its byte length minus
one. -/
theorem pow_byteLength_le {t : Nat} (ht : 0 < t) : 256 ^ (byteLength t - 1) ≤ t := by
  rw [pow256]
  have hs : 0 < Nat.size t := Nat.size_pos.mpr ht
  exact Nat.lt_size.mp (by unfold byteLength; omega)

/-- The byte length of zero is zero. -/
theorem byteLength_zero : byteLength 0 = 0 := by simp [byteLength]

/-- A number at least `256 ^ (b - 1)` and below `256 ^ b`, for positive `b`,
has byte length `b`. -/
theorem byteLength_eq {t b : Nat} (hb : 0 < b) (lo : 256 ^ (b - 1) ≤ t) (hi : t < 256 ^ b) :
    byteLength t = b := by
  rw [pow256] at lo hi
  have h₁ : Nat.size t ≤ 8 * b := Nat.size_le.mpr hi
  have h₂ : 8 * (b - 1) < Nat.size t := Nat.lt_size.mpr lo
  unfold byteLength
  omega

/-- A number below `2 ^ 256` has byte length at most 32. -/
theorem byteLength_le {t : Nat} (ht : t < 2 ^ 256) : byteLength t ≤ 32 := by
  have := Nat.size_le.mpr ht
  unfold byteLength
  omega

/-- A number with byte length at least 3 has raw mantissa `t / 256 ^ (b - 3)`. -/
theorem rawMantissa_of_three_le {t : Nat} (h : 3 ≤ byteLength t) :
    rawMantissa t = t / 256 ^ (byteLength t - 3) := by
  unfold rawMantissa
  split_ifs with h'
  · have : byteLength t = 3 := by omega
    simp [this]
  · rfl

/-- The raw mantissa is below `2 ^ 24`. -/
theorem rawMantissa_lt (t : Nat) : rawMantissa t < 2 ^ 24 := by
  have hlt := lt_pow_byteLength t
  unfold rawMantissa
  split_ifs with h
  · have : (256 : Nat) ^ byteLength t * 256 ^ (3 - byteLength t) = 2 ^ 24 := by
      rw [← pow_add, show byteLength t + (3 - byteLength t) = 3 by omega]; norm_num
    rw [← this]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : (2 : Nat) ^ 24 * 256 ^ (byteLength t - 3) = 256 ^ byteLength t := by
      rw [show (2 : Nat) ^ 24 = 256 ^ 3 by norm_num, ← pow_add,
        show 3 + (byteLength t - 3) = byteLength t by omega]
    rwa [this]

/-- A number with byte length above 3 has raw mantissa at least `2 ^ 16`. -/
theorem le_rawMantissa {t : Nat} (h : 3 < byteLength t) : 2 ^ 16 ≤ rawMantissa t := by
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [byteLength_zero] at h
    · exact ht
  have hlo := pow_byteLength_le ht
  rw [rawMantissa_of_three_le (by omega), Nat.le_div_iff_mul_le (by positivity)]
  have : (2 : Nat) ^ 16 * 256 ^ (byteLength t - 3) = 256 ^ (byteLength t - 1) := by
    rw [show (2 : Nat) ^ 16 = 256 ^ 2 by norm_num, ← pow_add,
      show 2 + (byteLength t - 3) = byteLength t - 1 by omega]
  rwa [this]

/-! ## The fields `getCompact` writes -/

/-- The mantissa `getCompact` writes is below `2 ^ 23`, so it never reaches
the sign bit. -/
theorem encodedMantissa_lt (t : Nat) : encodedMantissa t < 2 ^ 23 := by
  have := rawMantissa_lt t
  unfold encodedMantissa
  split_ifs with h
  · omega
  · omega

/-- When the exponent `getCompact` writes is at least 4, the mantissa is at
least `2 ^ 15`. -/
theorem le_encodedMantissa {t : Nat} (h : 4 ≤ encodedSize t) : 2 ^ 15 ≤ encodedMantissa t := by
  unfold encodedSize at h
  unfold encodedMantissa
  split_ifs at h ⊢ with hm
  · omega
  · have := le_rawMantissa (t := t) (by omega)
    omega

/-- For a number below `2 ^ 256` the exponent `getCompact` writes is at most
33, and it is 33 only with a mantissa below `2 ^ 16`. -/
theorem encodedSize_le {t : Nat} (ht : t < 2 ^ 256) :
    encodedSize t ≤ 33 ∧ (encodedSize t = 33 → encodedMantissa t < 2 ^ 16) := by
  have hb := byteLength_le ht
  have hr := rawMantissa_lt t
  unfold encodedSize encodedMantissa
  split_ifs with h
  · omega
  · omega

/-- When the exponent `getCompact` writes is at least 4, the mantissa is
`t / 256 ^ (encodedSize t - 3)`. -/
theorem encodedMantissa_of_four_le {t : Nat} (h : 4 ≤ encodedSize t) :
    encodedMantissa t = t / 256 ^ (encodedSize t - 3) := by
  unfold encodedSize at h ⊢
  unfold encodedMantissa
  split_ifs at h ⊢ with hm
  · rw [rawMantissa_of_three_le (by omega), Nat.div_div_eq_div_mul, ← pow_succ,
      show byteLength t - 3 + 1 = byteLength t + 1 - 3 by omega]
  · exact rawMantissa_of_three_le (by omega)

/-- When the exponent `getCompact` writes is at most 3, the mantissa is
`t * 256 ^ (3 - encodedSize t)`. -/
theorem encodedMantissa_of_le_three {t : Nat} (h : encodedSize t ≤ 3) :
    encodedMantissa t = t * 256 ^ (3 - encodedSize t) := by
  have hb : byteLength t ≤ 3 := by
    unfold encodedSize at h
    split_ifs at h <;> omega
  have hr : rawMantissa t = t * 256 ^ (3 - byteLength t) := by simp [rawMantissa, hb]
  unfold encodedSize at h ⊢
  unfold encodedMantissa
  rw [hr] at h ⊢
  split_ifs at h ⊢ with hm
  · rw [show 3 - byteLength t = (3 - (byteLength t + 1)) + 1 by omega, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel _ (by norm_num)]
  · rfl

/-- The natural number value of an encoding `getCompact` produces, for a
number below `2 ^ 256`: the exponent times `2 ^ 24` plus the mantissa. -/
theorem getCompact_toNat {t : Nat} (ht : t < 2 ^ 256) :
    (getCompact t).toNat = encodedSize t * 2 ^ 24 + encodedMantissa t := by
  have hm := encodedMantissa_lt t
  have hs := (encodedSize_le ht).1
  simp only [getCompact, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [UInt32.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have : encodedSize t * 2 ^ 24 ≤ 33 * 2 ^ 24 := Nat.mul_le_mul_right _ hs
  have h32 : (33 : Nat) * 2 ^ 24 + 2 ^ 23 ≤ 2 ^ 32 := by norm_num
  omega

/-- The exponent field of an encoding `getCompact` produces is the exponent it
wrote. -/
theorem compactSize_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    compactSize (getCompact t) = encodedSize t := by
  have hm := encodedMantissa_lt t
  rw [compactSize, getCompact_toNat ht]
  omega

/-- The word field of an encoding `getCompact` produces: the mantissa it wrote
when the exponent is above 3, and that mantissa shifted right by
`8 * (3 - nSize)` bits otherwise. -/
theorem compactWord_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    compactWord (getCompact t) =
      if encodedSize t ≤ 3 then encodedMantissa t / 256 ^ (3 - encodedSize t)
      else encodedMantissa t := by
  have hm := encodedMantissa_lt t
  have hmod : (getCompact t).toNat % 2 ^ 23 = encodedMantissa t := by
    rw [getCompact_toNat ht]
    omega
  rw [compactWord, compactSize_getCompact ht, hmod]

/-! ## Round trip and precision -/

/-- Decoding the encoding `getCompact` produces for `t` gives `t` with its low
`encodedSize t - 3` bytes cleared (none when the exponent is at most 3). -/
theorem setCompact_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    setCompact (getCompact t) = t / 256 ^ (compactSize (getCompact t) - 3) *
      256 ^ (compactSize (getCompact t) - 3) := by
  rw [setCompact, compactWord_getCompact ht, compactSize_getCompact ht]
  by_cases h : encodedSize t ≤ 3
  · rw [ite_eq_left h, ite_eq_left h, encodedMantissa_of_le_three h,
      Nat.mul_div_cancel _ (by positivity), show encodedSize t - 3 = 0 by omega]
    simp
  · rw [ite_eq_right h, ite_eq_right h, encodedMantissa_of_four_le (by omega)]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) ht)

/-- Decoding the encoding of `t` gives at most `t`. -/
theorem setCompact_getCompact_le {t : Nat} (ht : t < 2 ^ 256) :
    setCompact (getCompact t) ≤ t := by
  rw [setCompact_getCompact ht]
  exact Nat.div_mul_le_self _ _

/-- Decoding the encoding of `t` loses less than
`256 ^ (compactSize (getCompact t) - 3)`: `t` is below the decoded value plus
that power. -/
theorem lt_setCompact_getCompact_add {t : Nat} (ht : t < 2 ^ 256) :
    t < setCompact (getCompact t) + 256 ^ (compactSize (getCompact t) - 3) := by
  rw [setCompact_getCompact ht]
  exact Nat.lt_div_mul_add (by positivity)

/-- Decoding the encoding of `t` keeps at least `2 ^ 15 / (2 ^ 15 + 1)` of
`t`: `t * 2 ^ 15` is at most the decoded value times `2 ^ 15 + 1`. -/
theorem mul_le_setCompact_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    t * 2 ^ 15 ≤ setCompact (getCompact t) * (2 ^ 15 + 1) := by
  by_cases h : encodedSize t ≤ 3
  · rw [setCompact_getCompact ht, compactSize_getCompact ht, show encodedSize t - 3 = 0 by omega]
    simp only [pow_zero, Nat.div_one, Nat.mul_one]
    omega
  · have hm := le_encodedMantissa (t := t) (by omega)
    rw [encodedMantissa_of_four_le (by omega)] at hm
    rw [setCompact_getCompact ht, compactSize_getCompact ht]
    set P := (256 : Nat) ^ (encodedSize t - 3)
    have hP : 0 < P := by positivity
    have hlt := Nat.lt_div_mul_add (a := t) hP
    set m := t / P
    have : P * 2 ^ 15 ≤ m * P := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hm
    nlinarith

/-- A number of exponent `s ≥ 4` and mantissa `m` with `2 ^ 15 ≤ m < 2 ^ 23`:
any `v` in `[m * 256 ^ (s - 3), (m + 1) * 256 ^ (s - 3))` has `getCompact`
exponent `s` and mantissa `m`. -/
theorem encoded_of_window {v s m : Nat} (hs : 4 ≤ s) (hm₁ : 2 ^ 15 ≤ m) (hm₂ : m < 2 ^ 23)
    (lo : m * 256 ^ (s - 3) ≤ v) (hi : v < (m + 1) * 256 ^ (s - 3)) :
    encodedSize v = s ∧ encodedMantissa v = m := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
  simp only [show k + 4 - 3 = k + 1 by omega] at lo hi
  have hP : 0 < (256 : Nat) ^ k := by positivity
  have hdiv : v / 256 ^ (k + 1) = m :=
    Nat.div_eq_of_lt_le lo hi
  by_cases h16 : 2 ^ 16 ≤ m
  · -- Three significant mantissa bytes: the byte length is `k + 4`.
    have hb : byteLength v = k + 4 := by
      apply byteLength_eq (by omega)
      · calc (256 : Nat) ^ (k + 4 - 1) = 2 ^ 16 * 256 ^ (k + 1) := by
              rw [show k + 4 - 1 = 2 + (k + 1) by omega]; ring
          _ ≤ m * 256 ^ (k + 1) := Nat.mul_le_mul_right _ h16
          _ ≤ v := lo
      · calc v < (m + 1) * 256 ^ (k + 1) := hi
          _ ≤ 2 ^ 24 * 256 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 256 ^ (k + 4) := by ring
    have hr : rawMantissa v = m := by
      rw [rawMantissa_of_three_le (by omega), hb, show k + 4 - 3 = k + 1 by omega, hdiv]
    unfold encodedSize encodedMantissa
    rw [hr, hb, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · -- Two significant mantissa bytes: the byte length is `k + 3`, and the raw
    -- mantissa sets bit `0x00800000`.
    have hb : byteLength v = k + 3 := by
      apply byteLength_eq (by omega)
      · calc (256 : Nat) ^ (k + 3 - 1) = 2 ^ 8 * 256 ^ (k + 1) := by
              rw [show k + 3 - 1 = 1 + (k + 1) by omega]; ring
          _ ≤ m * 256 ^ (k + 1) := Nat.mul_le_mul_right _ (le_trans (by norm_num) hm₁)
          _ ≤ v := lo
      · calc v < (m + 1) * 256 ^ (k + 1) := hi
          _ ≤ 2 ^ 16 * 256 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 256 ^ (k + 3) := by ring
    have hr : rawMantissa v / 256 = m := by
      rw [rawMantissa_of_three_le (by omega), hb, show k + 3 - 3 = k by omega,
        Nat.div_div_eq_div_mul, ← pow_succ, hdiv]
    have hr₂ : 2 ^ 23 ≤ rawMantissa v := by
      rw [rawMantissa_of_three_le (by omega), hb, show k + 3 - 3 = k by omega,
        Nat.le_div_iff_mul_le hP]
      calc (2 : Nat) ^ 23 * 256 ^ k = 2 ^ 15 * 256 ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ m * 256 ^ (k + 1) := Nat.mul_le_mul_right _ hm₁
        _ ≤ v := lo
    unfold encodedSize encodedMantissa
    rw [ite_eq_left hr₂, ite_eq_left hr₂, hb, hr]
    exact ⟨rfl, rfl⟩

/-- Encoding the decoded value of an encoding `getCompact` produced gives that
encoding back: `getCompact` followed by `setCompact` and `getCompact` is
`getCompact`. -/
theorem getCompact_setCompact_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    getCompact (setCompact (getCompact t)) = getCompact t := by
  by_cases h : encodedSize t ≤ 3
  · rw [setCompact_getCompact ht, compactSize_getCompact ht, show encodedSize t - 3 = 0 by omega]
    simp
  · have hm₁ := le_encodedMantissa (t := t) (by omega)
    have hm₂ := encodedMantissa_lt t
    have hm := encodedMantissa_of_four_le (t := t) (by omega)
    rw [setCompact_getCompact ht, compactSize_getCompact ht, ← hm]
    obtain ⟨hs, hmant⟩ := encoded_of_window (v := encodedMantissa t * 256 ^ (encodedSize t - 3))
      (by omega) hm₁ hm₂ le_rfl
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
    simp only [getCompact, hs, hmant]

/-! ## Monotonicity -/

/-- A larger number has no smaller byte length. -/
theorem byteLength_mono {a b : Nat} (h : a ≤ b) : byteLength a ≤ byteLength b := by
  have := Nat.size_le_size h
  unfold byteLength
  omega

/-- Of two numbers with the same byte length, the larger has no smaller raw
mantissa. -/
theorem rawMantissa_le_of_byteLength_eq {a b : Nat} (h : a ≤ b)
    (hb : byteLength a = byteLength b) : rawMantissa a ≤ rawMantissa b := by
  unfold rawMantissa
  rw [hb]
  split_ifs
  · exact Nat.mul_le_mul_right _ h
  · exact Nat.div_le_div_right h

/-- A larger number has no smaller exponent in its `getCompact` encoding. -/
theorem encodedSize_mono {a b : Nat} (h : a ≤ b) : encodedSize a ≤ encodedSize b := by
  rcases (byteLength_mono h).lt_or_eq with hlt | heq
  · unfold encodedSize
    split_ifs <;> omega
  · have := rawMantissa_le_of_byteLength_eq h heq
    unfold encodedSize
    rw [heq]
    split_ifs <;> omega

/-- Twice a number is below 256 to the power of the exponent `getCompact`
writes for it: the top bit of the encoded bytes is clear. -/
theorem mul_two_lt_pow_encodedSize (t : Nat) : t * 2 < 256 ^ encodedSize t := by
  have hm := encodedMantissa_lt t
  by_cases h : encodedSize t ≤ 3
  · rw [encodedMantissa_of_le_three h] at hm
    have hp : (256 : Nat) ^ encodedSize t * 256 ^ (3 - encodedSize t) = 2 ^ 24 := by
      rw [← pow_add, show encodedSize t + (3 - encodedSize t) = 3 by omega]
      norm_num
    have hpos : 0 < (256 : Nat) ^ (3 - encodedSize t) := by positivity
    by_contra hc
    have := Nat.mul_le_mul_right (256 ^ (3 - encodedSize t)) (Nat.le_of_not_lt hc)
    nlinarith
  · rw [encodedMantissa_of_four_le (by omega)] at hm
    have hP : 0 < (256 : Nat) ^ (encodedSize t - 3) := by positivity
    have hlt := (Nat.div_lt_iff_lt_mul hP).mp hm
    have hp : (256 : Nat) ^ encodedSize t = 2 ^ 24 * 256 ^ (encodedSize t - 3) := by
      rw [show (2 : Nat) ^ 24 = 256 ^ 3 by norm_num, ← pow_add,
        show 3 + (encodedSize t - 3) = encodedSize t by omega]
    rw [hp]
    omega

/-- Encoding and then decoding is monotone on numbers below `2 ^ 256`: if
`a ≤ b < 2 ^ 256`, the decoded encoding of `a` is at most the decoded
encoding of `b`. -/
theorem setCompact_getCompact_mono {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 256) :
    setCompact (getCompact a) ≤ setCompact (getCompact b) := by
  have ha : a < 2 ^ 256 := lt_of_le_of_lt hab hb
  rw [setCompact_getCompact ha, setCompact_getCompact hb, compactSize_getCompact ha,
    compactSize_getCompact hb]
  rcases (encodedSize_mono hab).lt_or_eq with hlt | heq
  · by_cases hs : encodedSize b ≤ 3
    · rw [show encodedSize a - 3 = 0 by omega, show encodedSize b - 3 = 0 by omega]
      simpa using hab
    · have hm := le_encodedMantissa (t := b) (by omega)
      rw [encodedMantissa_of_four_le (by omega)] at hm
      set Pb := (256 : Nat) ^ (encodedSize b - 3)
      have h1 := mul_two_lt_pow_encodedSize a
      have h2 : (256 : Nat) ^ encodedSize a ≤ 256 ^ (encodedSize b - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (256 : Nat) ^ (encodedSize b - 1) = 2 * (2 ^ 15 * Pb) := by
        rw [show encodedSize b - 1 = 2 + (encodedSize b - 3) by omega, pow_add]
        ring
      have h4 : 2 ^ 15 * Pb ≤ b / Pb * Pb := Nat.mul_le_mul_right _ hm
      have h5 := Nat.div_mul_le_self a (256 ^ (encodedSize a - 3))
      omega
  · rw [heq]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hab)

/-! ## Idempotence on decoded targets -/

/-- A number below `256 ^ b` has byte length at most `b`. -/
theorem byteLength_le_of_lt_pow {t b : Nat} (h : t < 256 ^ b) : byteLength t ≤ b := by
  rw [pow256] at h
  have := Nat.size_le.mpr h
  unfold byteLength
  omega

/-- A number below `2 ^ 23 * 256 ^ k` has a `getCompact` exponent of at most
`k + 3`. -/
theorem encodedSize_le_of_lt {v k : Nat} (h : v < 2 ^ 23 * 256 ^ k) : encodedSize v ≤ k + 3 := by
  have hb : byteLength v ≤ k + 3 := by
    apply byteLength_le_of_lt_pow
    calc v < 2 ^ 23 * 256 ^ k := h
      _ ≤ 256 ^ 3 * 256 ^ k := Nat.mul_le_mul_right _ (by norm_num)
      _ = 256 ^ (k + 3) := by ring
  rcases hb.lt_or_eq with hlt | heq
  · unfold encodedSize
    split_ifs <;> omega
  · have hr : rawMantissa v < 2 ^ 23 := by
      rw [rawMantissa_of_three_le (by omega), heq, show k + 3 - 3 = k by omega,
        Nat.div_lt_iff_lt_mul (by positivity)]
      exact h
    unfold encodedSize
    rw [ite_eq_right (by omega)]
    omega

/-- A number below `2 ^ 256` and below `2 ^ 23 * 256 ^ k` that is a multiple
of `256 ^ min k 32` is unchanged by encoding and then decoding: its low bytes
that `getCompact` clears are already zero. -/
theorem setCompact_getCompact_of_dvd {v k : Nat} (hv : v < 2 ^ 256) (hlt : v < 2 ^ 23 * 256 ^ k)
    (hdvd : 256 ^ min k 32 ∣ v) : setCompact (getCompact v) = v := by
  have hs := encodedSize_le_of_lt hlt
  have h33 := (encodedSize_le hv).1
  rw [setCompact_getCompact hv, compactSize_getCompact hv]
  apply Nat.div_mul_cancel
  exact (Nat.pow_dvd_pow 256 (by omega)).trans hdvd

/-- Encoding a decoded target and decoding it again gives the same target:
`setCompact (getCompact (setCompact c)) = setCompact c` for every compact
value `c`, whatever its sign bit and overflow flag. -/
theorem setCompact_getCompact_setCompact (c : UInt32) :
    setCompact (getCompact (setCompact c)) = setCompact c := by
  have hw : compactWord c < 2 ^ 23 := by
    unfold compactWord
    split_ifs
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by norm_num))
    · exact Nat.mod_lt _ (by norm_num)
  have hv := setCompact_lt c
  by_cases h : compactSize c ≤ 3
  · have he : setCompact c = compactWord c := by simp [setCompact, h]
    apply setCompact_getCompact_of_dvd (k := 0) hv
    · rw [he]; simpa using hw
    · simp
  · have he : setCompact c = compactWord c * 256 ^ (compactSize c - 3) % 2 ^ 256 := by
      simp [setCompact, h]
    apply setCompact_getCompact_of_dvd (k := compactSize c - 3) hv
    · rw [he]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mul_lt_mul_of_pos_right hw (by positivity))
    · rw [he]
      have h256 : (256 : Nat) ^ min (compactSize c - 3) 32 ∣ 2 ^ 256 := by
        rw [show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num]
        exact Nat.pow_dvd_pow 256 (min_le_right _ _)
      rw [Nat.dvd_mod_iff h256]
      exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 256 (min_le_left _ _)) _

/-- A decoded target at most `x`, for `x` below `2 ^ 256`, is at most the
decoded encoding of `x`: rounding `x` through the compact encoding never
drops it below a target the encoding can represent. -/
theorem setCompact_le_setCompact_getCompact {c : UInt32} {x : Nat} (h : setCompact c ≤ x)
    (hx : x < 2 ^ 256) : setCompact c ≤ setCompact (getCompact x) := by
  calc setCompact c = setCompact (getCompact (setCompact c)) :=
        (setCompact_getCompact_setCompact c).symm
    _ ≤ setCompact (getCompact x) := setCompact_getCompact_mono h hx

/-! ## Flags -/

/-- The negative flag is clear on an encoding `getCompact` produces. -/
theorem compactNegative_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    compactNegative (getCompact t) = false := by
  have hm := encodedMantissa_lt t
  have hbit : (getCompact t).toNat / 2 ^ 23 % 2 = 0 := by
    rw [getCompact_toNat ht]
    omega
  unfold compactNegative
  rw [hbit]
  simp

/-- The overflow flag is clear on an encoding `getCompact` produces. -/
theorem compactOverflow_getCompact {t : Nat} (ht : t < 2 ^ 256) :
    compactOverflow (getCompact t) = false := by
  obtain ⟨hs, h33⟩ := encodedSize_le ht
  have hw := compactWord_getCompact ht
  have hsz := compactSize_getCompact ht
  have hm := encodedMantissa_lt t
  unfold compactOverflow
  rw [hsz]
  by_cases h : encodedSize t = 33
  · have := h33 h
    rw [hw, ite_eq_right (by omega)]
    simp only [h]
    have : ¬ (0xffff < encodedMantissa t) := by omega
    simp [this]
  · have : encodedSize t ≤ 32 := by omega
    have h1 : ¬ (34 < encodedSize t) := by omega
    have h2 : ¬ (33 < encodedSize t) := by omega
    have h3 : ¬ (32 < encodedSize t) := by omega
    simp [h1, h2, h3]

end BtcLean.Consensus.Pow
