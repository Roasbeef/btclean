import BtcLean.Impl.ISA.RV64.Chain.Go.Limbs
import BtcLean.Impl.ISA.RV64.Chain.Model.Take

/-!
  # Natural numbers in the simple heap

  The functions of `math/big` return numbers without leading zeros in new
  slices. The simple library computes with natural numbers and writes the
  result.

  Checked claims:
  * `give_limbs`: the new slice has the stated number and no leading zeros.
  * `digits_le`: a number of `n` bytes has few words.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The number of 64-bit words of a number without leading zeros. -/
def digits (v : Nat) : Nat := (Nat.size v + 63) / 64

/-- Allocate a slice with the words of a number. -/
def give (m : Memory) (v : Nat) : Memory :=
  take m (8 * digits v) fun i => BitVec.ofNat 8 (v / 256 ^ i)

variable {m : Memory} {v n : Nat} {a : Word}

/-- A number of `n` bytes has few words. -/
theorem digits_le (small : v < 256 ^ n) : 8 * digits v ≤ n + 7 := by
  have : Nat.size v ≤ 8 * n := Nat.size_le.mpr (by rwa [pow_mul])
  unfold digits
  omega

private theorem lt_digits (v : Nat) : v < 256 ^ (8 * digits v) := by
  have := Nat.lt_size_self v
  refine lt_of_lt_of_le this ?_
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  unfold digits
  omega

/-- The bytes of a number give its low part. -/
theorem number_bytes (byte : ∀ i < n, m (a + BitVec.ofNat 64 i) =
    BitVec.ofNat 8 (v / 256 ^ i)) : number m a n = v % 256 ^ n := by
  induction n with
  | zero => simp [number, Nat.mod_one]
  | succ n ih =>
    rw [number, ih fun i lt => byte i (by omega), byte n (Nat.lt_succ_self n), BitVec.toNat_ofNat,
      Nat.pow_succ 256, Nat.mod_mul (a := 256 ^ n), Nat.mul_comm (256 ^ n)]

/-- A range with the bytes of a number is a slice without leading zeros. -/
theorem digits_limbs (small : digits v < 2 ^ 32) (byte : ∀ i < 8 * digits v,
    m (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 (v / 256 ^ i)) :
    Limbs m a (digits v) (digits v) v where
  fit := le_rfl
  small := small
  value := by rw [number_bytes byte, Nat.mod_eq_of_lt (lt_digits v)]
  high some := by
    refine Nat.lt_size.mp ?_
    unfold digits at some ⊢
    omega

/-- The slice has the number. -/
theorem give_limbs (small : digits v < 2 ^ 32) (room : 8 * digits v ≤ heap.room m) :
    Limbs (give m v) (next m) (digits v) (digits v) v :=
  digits_limbs small fun i lt => take_byte (by omega) lt

end BtcLean.Impl.ISA.RV64.Chain.Model
