import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Parts of a word

  Checked claims:
  * Reading some bytes of a range of eight bytes returns a part of the word in this range.
  * A store of some bytes replaces this part and keeps the others.
  * A word is the disjunction of its shifted parts.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

/-- `len` bits of a word from bit `lo` on. -/
def part (lo len : Nat) (w : Word) : Word := (w.extractLsb' lo len).setWidth 64

variable {lo len i j k n a b c d : Nat} {w v x : Word} {m : Memory}

/-- One bit of a part. -/
theorem part_bit (le : len ≤ 64) :
    (part lo len w).getLsbD i = (decide (i < len) && w.getLsbD (lo + i)) := by
  rw [part, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases small : i < len
  · simp [small, show i < 64 by omega]
  · simp [small]

/-- The whole word. -/
theorem part_whole : part 0 64 w = w := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit le_rfl]
  simp [lt]

/-- A part of a part. -/
theorem part_part (le : a + b ≤ d) (small : d ≤ 64) : part a b (part c d w) = part (c + a) b w := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit (by omega), part_bit small, part_bit (by omega), Nat.add_assoc]
  by_cases inside : i < b
  · simp [inside, show a + i < d by omega]
  · simp [inside]

/-- Two adjacent parts. -/
theorem part_join (le : a + b ≤ 64) :
    part lo (a + b) w = part lo a w ||| part (lo + a) b w <<< a := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit le, BitVec.getLsbD_or, part_bit (by omega), BitVec.getLsbD_shiftLeft,
    part_bit (by omega)]
  by_cases low : i < a
  · simp [low, show i < a + b by omega]
  · by_cases high : i < a + b
    · simp [low, high, lt, show i - a < b by omega, show lo + a + (i - a) = lo + i by omega]
    · simp [low, high, show ¬i - a < b by omega]

/-- A part by a shift and a mask. -/
theorem part_mask (le : len ≤ 64) :
    part lo len w = (w >>> lo) &&& BitVec.ofNat 64 (2 ^ len - 1) := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit le, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]
  simp [lt]

/-- One bit of a word in memory. -/
theorem read_bit (le : n ≤ 8) : (readLE m x n).getLsbD i =
    (decide (i < 8 * n) && (m (x + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, BitVec.getLsbD_or, ih (by omega), BitVec.getLsbD_shiftLeft]
    change (_ || (decide (i < 64) && !decide (i < 8 * n) &&
      ((m (x + BitVec.ofNat 64 n)).setWidth 64).getLsbD (i - 8 * n))) = _
    rw [BitVec.getLsbD_setWidth]
    by_cases low : i < 8 * n
    · simp [low, show i < 8 * (n + 1) by omega]
    · by_cases high : i < 8 * (n + 1)
      · rw [show i / 8 = n by omega, show i - 8 * n = i % 8 by omega]
        simp [low, high, show i < 64 by omega, show i % 8 < 64 by omega]
      · have : (m (x + BitVec.ofNat 64 n)).getLsbD (i - 8 * n) = false :=
          BitVec.getLsbD_of_ge _ _ (by omega)
        simp [low, high, this]

/-- Reading some of eight bytes. -/
theorem read_part (le : k + n ≤ 8) :
    readLE m (x + BitVec.ofNat 64 k) n = part (8 * k) (8 * n) (readLE m x 8) := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [read_bit (by omega), part_bit (by omega), read_bit le_rfl]
  by_cases inside : i < 8 * n
  · rw [show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
    simp [inside, show 8 * k + i < 8 * 8 by omega]
  · simp [inside]

/-- The distance of two offsets. -/
theorem gap (i k : Nat) : x + BitVec.ofNat 64 i - (x + BitVec.ofNat 64 k) =
    BitVec.ofNat 64 i - BitVec.ofNat 64 k := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have : x + -x = 0 := BitVec.add_right_neg x
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  calc x + BitVec.ofNat 64 i + (-x + -BitVec.ofNat 64 k)
      = (x + -x) + (BitVec.ofNat 64 i + -BitVec.ofNat 64 k) := by ac_rfl
    _ = _ := by rw [this]; exact BitVec.zero_add _

/-- One bit after a store of some of eight bytes. -/
theorem store_bit (le : k + n ≤ 8) (lt : i < 64) :
    (readLE (storeLE n m (x + BitVec.ofNat 64 k) v) x 8).getLsbD i =
      if 8 * k ≤ i ∧ i < 8 * (k + n) then v.getLsbD (i - 8 * k)
      else (readLE m x 8).getLsbD i := by
  rw [read_bit le_rfl, read_bit le_rfl]
  unfold storeLE
  dsimp only
  rw [gap, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := i / 8) (by omega)]
  by_cases inside : 8 * k ≤ i ∧ i < 8 * (k + n)
  · have off : (2 ^ 64 - k + i / 8) % 2 ^ 64 = i / 8 - k := by omega
    rw [ite_eq_left inside, off, ite_eq_left (by omega), BitVec.truncate,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show 8 * (i / 8 - k) + i % 8 = i - 8 * k by omega]
    simp [show i < 8 * 8 by omega, show i % 8 < 8 by omega]
  · rw [ite_eq_right inside]
    split
    · omega
    · rfl

/-- The replaced part after a store. -/
theorem store_same (le : k + n ≤ 8) :
    part (8 * k) (8 * n) (readLE (storeLE n m (x + BitVec.ofNat 64 k) v) x 8) =
      part 0 (8 * n) v := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit (by omega), part_bit (by omega)]
  by_cases inside : i < 8 * n
  · rw [store_bit le (by omega), ite_eq_left (by omega),
      show 8 * k + i - 8 * k = 0 + i by omega]
  · simp [inside]

/-- Another part after a store. -/
theorem store_other (le : k + n ≤ 8) (small : a + b ≤ 8) (apart : a + b ≤ k ∨ k + n ≤ a) :
    part (8 * a) (8 * b) (readLE (storeLE n m (x + BitVec.ofNat 64 k) v) x 8) =
      part (8 * a) (8 * b) (readLE m x 8) := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [part_bit (by omega), part_bit (by omega)]
  by_cases inside : i < 8 * b
  · rw [store_bit le (by omega), ite_eq_right (by omega)]
  · simp [inside]

end BtcLean.Impl.ISA.Tape
