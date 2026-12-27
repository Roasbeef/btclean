import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # How the Go compiler divides a duration by a second on x86-64

  The product is the same as on RV64. The machine gives its upper half in a
  register.

  Checked claims:
  * `seconds_high`: the upper half and the shift give the number of seconds.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.X86.Wide

/-- The upper half of the product, shifted, has the seconds. -/
theorem seconds_high {t : Nat} (small : t < 2 ^ 32) :
    (signedHighPart 4951760157141521100#64 (BitVec.ofNat 64 (t * 1000000000))).sshiftRight 28 =
      BitVec.ofNat 64 t := by
  have nanos : (BitVec.ofNat 64 (t * 1000000000)).toInt = t * 1000000000 := by
    have eq : (BitVec.ofNat 64 (t * 1000000000)).toNat = t * 1000000000 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [eq]; omega), eq, Nat.cast_mul]
    rfl
  have high : signedHighPart 4951760157141521100#64 (BitVec.ofNat 64 (t * 1000000000)) =
      BitVec.ofNat 64 (4951760157141521100 * (t * 1000000000) / 2 ^ 64) := by
    rw [signedHighPart, nanos, show (4951760157141521100#64).toInt = 4951760157141521100 from rfl,
      ← BitVec.ofInt_natCast]
    congr 1
  have low : (BitVec.ofNat 64 (4951760157141521100 * (t * 1000000000) / 2 ^ 64)).toNat =
      4951760157141521100 * (t * 1000000000) / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [high, BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, low]
    omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, low, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by omega)]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Chain
