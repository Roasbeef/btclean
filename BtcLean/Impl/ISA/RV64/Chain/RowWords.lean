import BtcLean.Impl.ISA.HeapUnits
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Word arithmetic for rows of records

  A vector gives the start and the end of its records. The code computes the
  number of records and new addresses with shifts and sums of words.

  Checked claims:
  * `hash_count`: a shift by 5 gives the number of 32-byte hashes.
  * `row_ends`: only an empty row has equal ends.
  * `double`: the words for a block of twice the size.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

variable {b : Word} {n : Nat}

/-- The distance to an address behind the start. -/
theorem add_sub_cancel_word (a b : Word) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- Only zero is the word zero. -/
theorem ofNat_zero {n : Nat} (small : n < 2 ^ 64) (eq : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have := congrArg BitVec.toNat eq
  rwa [toNat_small small] at this

/-- Two shifts clear the upper half. -/
theorem up_down {n : Nat} (small : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 32 >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The number of hashes in a range. -/
theorem hash_count (small : 32 * n < 2 ^ 63) :
    (b + BitVec.ofNat 64 (32 * n) - b).sshiftRight 5 = BitVec.ofNat 64 n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  have low : (BitVec.ofNat 64 (32 * n)).toNat = 32 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, low]; omega),
    BitVec.toNat_ushiftRight, low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]
  omega

/-- A row that is not empty has different ends. -/
theorem row_ends (some : 0 < n) (small : 32 * n < 2 ^ 64) : ¬b = b + BitVec.ofNat 64 (32 * n) := by
  intro eq
  have : (b + BitVec.ofNat 64 (32 * n) - b).toNat = 0 := by rw [← eq, BitVec.sub_self]; rfl
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  omega

/-- The stack of a called function below a frame of 112 bytes. -/
theorem scratch_word (x : Word) : x - 112#64 - 4096#64 = x - 4208#64 := by
  rw [BitVec.sub_sub]
  rfl

/-- Different distances lead to different addresses. -/
theorem offsets_ne {o q : Nat} (lt : o < q) (small : q < 2 ^ 64) :
    ¬b + BitVec.ofNat 64 o = b + BitVec.ofNat 64 q := by
  intro eq
  have := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp eq)
  rw [toNat_small small, toNat_small (by omega)] at this
  omega

/-- The new size is twice the old one. -/
theorem double (small : 64 * n ≤ largeLimit) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 n = BitVec.ofNat 64 (2 * n) ∧
      ¬(BitVec.ofNat 64 (2 * n)).toNat < (BitVec.ofNat 64 n).toNat ∧
      (BitVec.ofNat 64 (2 * n)).toNat ≤ (18446744073709551615#64 >>> 6).toNat ∧
      BitVec.ofNat 64 (2 * n) <<< 5 = BitVec.ofNat 64 (64 * n) := by
  unfold largeLimit at small
  rw [toNat_small (by omega : 2 * n < 2 ^ 64), toNat_small (by omega : n < 2 ^ 64),
    show (18446744073709551615#64 >>> 6).toNat = 288230376151711743 by decide]
  refine ⟨by rw [← BitVec.ofNat_add, Nat.two_mul], by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_small (by omega), toNat_small (by omega), Nat.shiftLeft_eq]
  omega

/-- The lowest bit is the parity. -/
theorem parity_word (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The end of the pairs in a row of hashes. -/
theorem pairs_word (some : 1 < n) (small : 32 * n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 18446744073709551614#64) >>> 1 <<< 6 + (b + 64#64) =
      b + BitVec.ofNat 64 (64 * (n / 2)) := by
  have one : BitVec.ofNat 64 n + 18446744073709551614#64 = BitVec.ofNat 64 (n - 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
    omega
  have two : BitVec.ofNat 64 (n - 2) >>> 1 <<< 6 = BitVec.ofNat 64 (64 * (n / 2 - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_small (by omega),
      toNat_small (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [one, two, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- Half of an even number. -/
theorem half_word {k : Nat} (small : 2 * k < 2 ^ 64) :
    BitVec.ofNat 64 (2 * k) >>> 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_small small, toNat_small (by omega),
    Nat.shiftRight_eq_div_pow]
  omega

/-- The size of a row of hashes. -/
theorem row_size {k : Nat} (small : 32 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_small small, toNat_small (by omega), Nat.shiftLeft_eq]
  omega

/-- The number of hashes in a row of this size. -/
theorem row_count {k : Nat} (small : 32 * k < 2 ^ 63) :
    (BitVec.ofNat 64 (32 * k)).sshiftRight 5 = BitVec.ofNat 64 k := by
  have := hash_count (b := 0#64) small
  rwa [BitVec.zero_add, BitVec.sub_zero] at this

end BtcLean.Impl.ISA.RV64.Chain
