import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # How the Go compiler divides a duration by a second

  Go counts a duration in nanoseconds. The compiler replaces the division by a
  billion with a product and two shifts.

  Checked claims:
  * `seconds_word`: the product and the shifts give the number of seconds.
  * `seconds_sign`: the word that corrects negative durations is zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

variable {t : Nat}

private theorem nanos_toNat (small : t < 2 ^ 32) :
    (BitVec.ofNat 64 (t * 1000000000)).toNat = t * 1000000000 := by
  rw [BitVec.toNat_ofNat]
  omega

private theorem shift_signed {x : BitVec 64} (small : x.toNat < 2 ^ 63) (n : Nat) :
    x.sshiftRight n = x >>> n := by
  apply BitVec.sshiftRight_eq_of_msb_false
  rw [BitVec.msb_eq_false_iff_two_mul_lt]
  omega

/-- A duration has no sign. -/
theorem seconds_sign (small : t < 2 ^ 32) :
    (BitVec.ofNat 64 (t * 1000000000)).sshiftRight 63 = 0#64 := by
  rw [shift_signed (by rw [nanos_toNat small]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nanos_toNat small, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- The upper half of the product, shifted, has the seconds. -/
theorem seconds_word (small : t < 2 ^ 32) :
    (BitVec.setWidth 64 ((4951760157141521100#128 *
      BitVec.signExtend 128 (BitVec.ofNat 64 (t * 1000000000))) >>> 64)).sshiftRight 28 =
      BitVec.ofNat 64 t := by
  have wide : (BitVec.signExtend 128 (BitVec.ofNat 64 (t * 1000000000))).toNat =
      t * 1000000000 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false, BitVec.toNat_setWidth, nanos_toNat small]
    · omega
    · rw [BitVec.msb_eq_false_iff_two_mul_lt, nanos_toNat small]
      omega
  have high : (BitVec.setWidth 64 ((4951760157141521100#128 *
      BitVec.signExtend 128 (BitVec.ofNat 64 (t * 1000000000))) >>> 64)).toNat =
      4951760157141521100 * (t * 1000000000) / 2 ^ 64 := by
    have fits : 4951760157141521100 * (t * 1000000000) < 2 ^ 127 := by omega
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, wide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4951760157141521100 < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : 4951760157141521100 * (t * 1000000000) < 2 ^ 128),
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (lt_trans fits (by decide))
  rw [shift_signed (by rw [high]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, high, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by omega)]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Chain
