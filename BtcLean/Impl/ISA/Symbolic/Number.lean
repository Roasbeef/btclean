import BtcLean.Consensus.Pow.CheckProofOfWork
import BtcLean.Impl.ISA.Symbolic.Reads

/-!
  # Long numbers in memory

  Both clients keep 256-bit numbers as little-endian bytes, which the code
  reads in words. `number` is the value of a byte range.

  Checked claims:
  * A number splits at every byte.
  * The value of a loaded word is the number of its bytes.
  * A number of `4 * k` bytes is the sum of its `k` words of 32 bits.
  * `total_size`: the highest word that is not zero gives the size of a number.
  * Changes elsewhere keep a number.
  * The bytes of a hash give the number that the proof-of-work rule reads.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The little-endian value of the `n` bytes at `a`. -/
def number (m : Memory) (a : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => number m a n + (m (a + BitVec.ofNat 64 n)).toNat * 256 ^ n

/-- The sum of 32-bit words with increasing weights. -/
def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total w k + w k * 2 ^ (32 * k)

/-- The value of the 32-bit word `i` of a number at `a`. -/
def limb (m : Memory) (a : Word) (i : Nat) : Nat := (readLE m (a + BitVec.ofNat 64 (4 * i)) 4).toNat

variable {m heap : Memory} {a : Word} {n k j : Nat} {rs : List (Word × Nat)} {w z : Nat → Nat}

/-- A number of `n` bytes is below `256 ^ n`. -/
theorem number_lt (m : Memory) (a : Word) (n : Nat) : number m a n < 256 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [number, pow_succ]
    have := (m (a + BitVec.ofNat 64 n)).isLt
    have step : (m (a + BitVec.ofNat 64 n)).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A number splits at every byte. -/
theorem number_split (m : Memory) (a : Word) (j k : Nat) :
    number m a (j + k) = number m a j + 256 ^ j * number m (a + BitVec.ofNat 64 j) k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    rw [← Nat.add_assoc, number, ih, number, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
    ring

/-- The value of a loaded word. -/
theorem readLE_toNat (m : Memory) (a : Word) (small : n ≤ 8) :
    (readLE m a n).toNat = number m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have low := number_lt m a n
    have byte := (m (a + BitVec.ofNat 64 n)).isLt
    have pow : (256 : Nat) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
    have top : (m (a + BitVec.ofNat 64 n)).toNat * 2 ^ (8 * n) < 2 ^ 64 := by
      calc (m (a + BitVec.ofNat 64 n)).toNat * 2 ^ (8 * n)
          < 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_lt_mul_of_pos_right byte (by positivity)
        _ = 2 ^ (8 + 8 * n) := (pow_add ..).symm
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [readLE, number, BitVec.toNat_or, ih (by omega), BitVec.toNat_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans byte (by decide)), Nat.shiftLeft_eq, Nat.mod_eq_of_lt top,
      Nat.or_comm, pow, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by rwa [← pow]), Nat.add_comm]

/-- A word of a number is below 2^32. -/
theorem limb_lt (m : Memory) (a : Word) (i : Nat) : limb m a i < 2 ^ 32 := by
  rw [limb, readLE_toNat _ _ (by decide)]
  exact number_lt m _ 4

/-- The low half of a loaded 32-bit word is the word. -/
theorem limb_low (m : Memory) (a : Word) (i : Nat) :
    ((readLE m (a + BitVec.ofNat 64 (4 * i)) 4).setWidth 32).toNat = limb m a i := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (limb_lt m a i)

/-- A number is the sum of its words. -/
theorem number_words (m : Memory) (a : Word) (k : Nat) :
    number m a (4 * k) = total (limb m a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, number_split, ih, total, limb, readLE_toNat _ _ (by decide), pow_mul,
      Nat.mul_comm]
    congr 2
    rw [pow_mul]
    norm_num

/-- Words below 2^32 give a sum below the next weight. -/
theorem total_lt (h : ∀ i < k, w i < 2 ^ 32) : total w k < 2 ^ (32 * k) := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    have low := ih fun i lt => h i (by omega)
    have step : w k * 2 ^ (32 * k) ≤ (2 ^ 32 - 1) * 2 ^ (32 * k) :=
      Nat.mul_le_mul_right _ (by have := h k (by omega); omega)
    have next : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by rw [← pow_add]; congr 1; omega
    rw [total, next]
    omega

/-- The sum depends on the first words only. -/
theorem total_congr (h : ∀ i < k, w i = z i) : total w k = total z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, total, ih fun i lt => h i (by omega), h k (by omega)]

/-- The first word from the top that differs decides the order. -/
theorem total_order (small : ∀ i < k, w i < 2 ^ 32) (lt : j < k) (less : w j < z j)
    (same : ∀ i, j < i → i < k → w i = z i) : total w k < total z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total, total]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [same k lt (by omega)]
      exact Nat.add_lt_add_right
        (ih (fun i lt => small i (by omega)) lt fun i one two => same i one (by omega)) _
    · have low := total_lt fun i lt => small i (Nat.lt_succ_of_lt lt)
      have : (w j + 1) * 2 ^ (32 * j) ≤ z j * 2 ^ (32 * j) := Nat.mul_le_mul_right _ less
      rw [Nat.add_mul] at this
      omega

/-- A sum is at least each of its terms. -/
theorem total_ge (lt : j < k) : w j * 2 ^ (32 * j) ≤ total w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact Nat.le_add_right_of_le (ih lt)
    · exact Nat.le_add_left _ _

/-- Zeros at the top do not count. -/
theorem total_zeros (le : j ≤ k) (h : ∀ i, j ≤ i → i < k → w i = 0) : total w k = total w j := by
  induction k with
  | zero => rw [Nat.le_zero.mp le]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · rw [total, h k (by omega) (by omega), Nat.zero_mul, Nat.add_zero,
        ih (by omega) fun i one two => h i one (by omega)]
    · rfl

/-- A number whose eight words are zero. -/
theorem number_zero (h : ∀ i < 8, limb m a i = 0) : number m a 32 = 0 := by
  rw [number_words _ _ 8, total_zeros (Nat.zero_le 8) fun i _ lt => h i lt, total]

/-- The size of a sum is the size of its top word above the words below. -/
theorem total_size (lt : j < k) (small : ∀ i < j, w i < 2 ^ 32) (some : w j ≠ 0)
    (zeros : ∀ i, j < i → i < k → w i = 0) :
    Nat.size (total w k) = 32 * j + Nat.size (w j) := by
  rw [total_zeros (j := j + 1) lt fun i one two => zeros i one two, total]
  have low := total_lt small
  have pos : 0 < Nat.size (w j) := Nat.size_pos.mpr (Nat.pos_of_ne_zero some)
  have high : w j < 2 ^ Nat.size (w j) := Nat.lt_size_self _
  have least : 2 ^ (Nat.size (w j) - 1) ≤ w j := Nat.lt_size.mp (by omega)
  apply Nat.le_antisymm
  · rw [Nat.size_le, pow_add]
    calc total w j + w j * 2 ^ (32 * j) < (w j + 1) * 2 ^ (32 * j) := by rw [Nat.add_mul]; omega
      _ ≤ 2 ^ Nat.size (w j) * 2 ^ (32 * j) := Nat.mul_le_mul_right _ high
      _ = 2 ^ (32 * j) * 2 ^ Nat.size (w j) := Nat.mul_comm ..
  · have : 32 * j + (Nat.size (w j) - 1) < Nat.size (total w j + w j * 2 ^ (32 * j)) := by
      rw [Nat.lt_size, pow_add, Nat.mul_comm]
      exact le_trans (Nat.mul_le_mul_right _ least) (Nat.le_add_left ..)
    omega

/-- Changes elsewhere keep a number. -/
theorem number_changes (c : Changes rs m heap) (h : Clear rs a n) :
    number heap a n = number m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number, number, ih fun r mem i lt => h r mem i (by omega)]
    congr 2
    exact congrArg BitVec.toNat (c.byte h (Nat.lt_succ_self n))

/-- The bytes `bs` are in memory at `a`. -/
def Bytes (m : Memory) (a : Word) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m (a + BitVec.ofNat 64 i) = bs[i].toBitVec

private theorem number_foldr (bs : List UInt8) (h : Bytes m a bs) :
    number m a bs.length = bs.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have first := h 0 (Nat.zero_lt_succ _)
    have rest : Bytes m (a + BitVec.ofNat 64 1) bs := fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      exact h (i + 1) (Nat.succ_lt_succ lt)
    rw [List.length_cons, Nat.add_comm, number_split, ih rest, List.foldr_cons]
    simp only [number, first, List.getElem_cons_zero, Nat.zero_add, pow_zero, Nat.mul_one, pow_one]
    rfl

/-- The number that proof of work reads from a hash. -/
theorem number_hash {hash : Hash256} (h : Bytes m a hash.bytes) :
    number m a 32 = Consensus.Pow.hashToNat hash := by
  have := number_foldr hash.bytes h
  rwa [show hash.bytes.length = 32 by rw [Hash256.bytes, hash.length_val]] at this

end BtcLean.Impl.ISA.Symbolic
