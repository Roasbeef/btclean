import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Consensus.SequenceLocks
import Std.Tactic.BVDecide

/-!
  # Relative lock times in registers on RV64

  `CalculateSequenceLocks` keeps a height and a time as signed numbers. The
  value -1 stands for no lock. The heights of the spent coins are in an array
  of 32-bit numbers, and the function overwrites the entries of inputs without
  a relative lock.

  Checked claims:
  * The bit operations of the code test the flags of a sequence number and
    read its value.
  * `step_fits`: every step keeps the locks far from an overflow.
  * A store into the array of heights keeps the other heights.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {m heap : Memory} {a b : Word} {hs : List Nat} {i j k n h : Nat}
  {al step : Nat} {α : Type} {row : Word → α → Memory → Prop} {xs : List α}

/-- A small integer in a register. -/
theorem toInt_ofInt {z : Int} (low : -2 ^ 63 ≤ z) (high : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The low half of an integer. -/
theorem half_ofInt (z : Int) : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

/-- The low half of a small integer, signed. -/
theorem signed_ofInt {z : Int} (low : -2 ^ 31 ≤ z) (high : z < 2 ^ 31) :
    ((BitVec.ofInt 64 z).setWidth 32).signExtend 64 = BitVec.ofInt 64 z := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofInt (by omega) (by omega),
    BitVec.toInt_setWidth, BitVec.toNat_ofInt]
  have : ((z % ((2 ^ 64 : Nat) : Int)).toNat : Int) = z % 2 ^ 64 := by omega
  rw [this, Int.bmod_def]
  omega

/-- The sign bit switches the relative lock off. -/
theorem sequence_disabled (x : UInt32) :
    (x.toBitVec.signExtend 64).toInt < 0 ↔ x &&& sequenceLockTimeDisableFlag ≠ 0 := by
  have := BitVec.slt_iff_toInt_lt (x := x.toBitVec.signExtend 64) (y := 0#64)
  rw [BitVec.toInt_zero] at this
  rw [← this, sequenceLockTimeDisableFlag, ne_eq, ← UInt32.toBitVec_inj]
  generalize h : x.toBitVec = y
  simp only [UInt32.toBitVec_and, h]
  change _ ↔ ¬(y &&& 0x80000000#32 = 0#32)
  clear h this
  bv_decide

/-- Bit 22 selects a lock by height. -/
theorem sequence_by_height (x : UInt32) :
    ((x.toBitVec.signExtend 64 &&& 4194304#64).setWidth 32).signExtend 64 = 0#64 ↔
      x &&& sequenceLockTimeTypeFlag = 0 := by
  rw [sequenceLockTimeTypeFlag, ← UInt32.toBitVec_inj]
  generalize h : x.toBitVec = y
  simp only [UInt32.toBitVec_and, h]
  change _ ↔ (y &&& 0x400000#32 = 0#32)
  clear h
  bv_decide

/-- The value has 16 bits. -/
theorem relative_lt (x : UInt32) : relativeLockValue x < 2 ^ 16 := by
  rw [relativeLockValue, UInt32.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem value_word (x : UInt32) :
    (x.toBitVec &&& 65535#32).setWidth 64 = BitVec.ofNat 64 (relativeLockValue x) :=
  (BitVec.ofNat_toNat 64 (x.toBitVec &&& 65535#32)).symm

/-- The low half of the sequence number is the value. -/
theorem sequence_value (x : UInt32) :
    x.toBitVec.signExtend 64 &&& 65535#64 = BitVec.ofNat 64 (relativeLockValue x) := by
  rw [← value_word]
  generalize x.toBitVec = y
  bv_decide

/-- The low half of the shifted sequence number is the value in seconds. -/
theorem sequence_seconds (x : UInt32) :
    ((x.toBitVec <<< 9).signExtend 64 &&& 33553920#64) <<< 32 >>> 32 =
      BitVec.ofNat 64 (relativeLockSeconds x) := by
  have : BitVec.ofNat 64 (relativeLockSeconds x) =
      BitVec.ofNat 64 (relativeLockValue x) <<< 9 := by
    apply BitVec.eq_of_toNat_eq
    rw [relativeLockSeconds, sequenceLockTimeGranularity, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [this, ← value_word]
  generalize x.toBitVec = y
  bv_decide

/-- The last time without the lock. -/
theorem time_lock (s t : Nat) :
    BitVec.ofNat 64 s + (BitVec.ofNat 64 t + 18446744073709551615#64) =
      BitVec.ofInt 64 ((t : Int) + (s : Int) - 1) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast, BitVec.add_comm (BitVec.ofNat 64 t) (BitVec.ofNat 64 s),
    BitVec.add_assoc]
  rfl

/-- A median of block times has 32 bits. -/
theorem median_lt (previous : List BlockHeader) : medianTimePast previous < 2 ^ 32 := by
  by_cases none : previous = []
  · subst none
    decide
  · obtain ⟨x, -, eq⟩ := medianTimePast_mem none
    rw [eq]
    exact x.time.toNat_lt

/-- The number of heights as a shift of the size. -/
theorem quarter_count (small : n < 2 ^ 61) :
    (BitVec.ofNat 64 (4 * n)).sshiftRight 2 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

/-- One less. -/
theorem less_one (small : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n + 18446744073709551615#64).setWidth 32).signExtend 64 =
      BitVec.ofInt 64 ((n : Int) - 1) := by
  have : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofInt 64 ((n : Int) - 1) := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast]
    rfl
  rw [this, signed_ofInt (by omega) (by omega)]

/-- The last height without the lock. -/
theorem height_lock (small : k + h < 2 ^ 31) :
    ((((BitVec.ofNat 64 k + BitVec.ofNat 64 h).setWidth 32).signExtend 64 +
      18446744073709551615#64).setWidth 32).signExtend 64 =
        BitVec.ofInt 64 ((h : Int) + (k : Int) - 1) := by
  rw [count_up small, less_one small, Nat.cast_add, Int.add_comm]

/-- The height below, but not below the genesis block. -/
theorem height_below (small : h < 2 ^ 31) :
    BitVec.ofInt 64 ((h : Int) - 1) &&&
        (BitVec.ofInt 64 ((h : Int) - 1) ^^^ 18446744073709551615#64).sshiftRight 63 =
      BitVec.ofNat 64 (h - 1) := by
  cases h with
  | zero => decide
  | succ h =>
    rw [Nat.cast_succ, Int.add_sub_cancel, BitVec.ofInt_natCast, Nat.add_sub_cancel]
    have lt : BitVec.ofNat 64 h < 0x80000000#64 := by
      rw [BitVec.lt_def, toNat_small (by omega)]
      exact (by omega : h < 2 ^ 31)
    generalize BitVec.ofNat 64 h = y at lt ⊢
    bv_decide

/-- The low half of a double word that was written in halves. -/
theorem read_half (m : Memory) (a v : Word) :
    (readLE (storeLE 4 m a v) a 8).setWidth 32 = v.setWidth 32 := by
  have low : (readLE (storeLE 4 m a v) a 8).setWidth 32 =
      (readLE (storeLE 4 m a v) a 4).setWidth 32 := by
    generalize storeLE 4 m a v = heap
    simp only [readLE]
    generalize heap (a + BitVec.ofNat 64 0) = b0
    generalize heap (a + BitVec.ofNat 64 1) = b1
    generalize heap (a + BitVec.ofNat 64 2) = b2
    generalize heap (a + BitVec.ofNat 64 3) = b3
    generalize heap (a + BitVec.ofNat 64 4) = b4
    generalize heap (a + BitVec.ofNat 64 5) = b5
    generalize heap (a + BitVec.ofNat 64 6) = b6
    generalize heap (a + BitVec.ofNat 64 7) = b7
    bv_decide
  rw [low, read_four]
  exact narrow_wide _

/-- The two locks are far from an overflow. -/
structure LockFits (l : Int × Int) : Prop where
  /-- The height has 32 bits with its sign. -/
  height : -1 ≤ l.1 ∧ l.1 < 2 ^ 31
  /-- The time has 64 bits with its sign. -/
  time : -1 ≤ l.2 ∧ l.2 < 2 ^ 33

/-- A step keeps the locks far from an overflow. -/
theorem step_fits {l : Int × Int} {f : Nat → Nat} {x : TxIn} (fits : LockFits l)
    (high : h + 2 ^ 16 ≤ 2 ^ 31) (times : ∀ k, f k < 2 ^ 32) :
    LockFits (sequenceLockStep f l (x, h)) := by
  obtain ⟨one, two⟩ := fits
  have value := relative_lt x.sequence
  have time := times (h - 1)
  unfold sequenceLockStep
  split_ifs
  · exact ⟨one, two⟩
  · refine ⟨one, ?_⟩
    simp only [relativeLockSeconds, sequenceLockTimeGranularity, Nat.shiftLeft_eq]
    omega
  · refine ⟨?_, two⟩
    simp only
    omega

/-- The record with the index `i`. -/
theorem Rows.at (rows : Rows p row step a xs m) (lt : i < xs.length) :
    row (a + BitVec.ofNat 64 (step * i)) xs[i] m := by
  induction xs generalizing a i with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases i with
    | zero => rw [Nat.mul_zero, BitVec.add_zero]; exact rows.1
    | succ i =>
      have := ih rows.2 (Nat.lt_of_succ_lt_succ lt)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm step, ← Nat.mul_succ] at this

/-- The array of heights at `b` from the index `i`. The address has the form in
which the code computes it. -/
def HeightsAt (b : Word) (hs : List Nat) (i : Nat) (m : Memory) : Prop :=
  ∀ k, i ≤ k → ∀ lt : k < hs.length,
    readLE m (BitVec.ofNat 64 k <<< 2 + b) 4 = BitVec.ofNat 64 hs[k]

/-- An entry is a part of the array. -/
theorem height_part (lt : i < n) (small : n < 2 ^ 61) :
    Part (BitVec.ofNat 64 i <<< 2 + b, 4) (b, 4 * n) := by
  rw [shift_two, BitVec.add_comm]
  refine part_of At.add At.base ?_
  rw [show (0 : Word) = 0#64 from rfl, BitVec.sub_zero, toNat_small (by omega)]
  omega

/-- The program may write every entry. -/
theorem height_owned (own : Owned p.readable p.writable 4 (b, 4 * n)) (lt : i < n)
    (small : n < 2 ^ 61) :
    Owned p.readable p.writable 4 (BitVec.ofNat 64 i <<< 2 + b, 4) := by
  have inside : (BitVec.ofNat 64 (4 * i) - 0#64).toNat + 4 ≤ 4 * n := by
    rw [BitVec.sub_zero, toNat_small (by omega)]
    omega
  rw [shift_two, BitVec.add_comm]
  refine ⟨⟨aligned_of At.add At.base own.aligned (by decide) (by decide) ?_,
    span_of At.add At.base inside own.read⟩, span_of At.add At.base inside own.write⟩
  rw [show (0 : Word) = 0#64 from rfl, BitVec.sub_zero, toNat_small (by omega)]
  omega

/-- A store in front of the array keeps the rest. -/
theorem HeightsAt.store (rows : HeightsAt b hs i m) (small : hs.length < 2 ^ 61) (v : Word) :
    HeightsAt b hs (i + 1) (storeLE 4 m (BitVec.ofNat 64 i <<< 2 + b) v) := by
  intro k le lt
  rw [← rows k (by omega) lt, shift_two, shift_two, BitVec.add_comm _ b, BitVec.add_comm _ b]
  exact read_miss (apart_of At.add At.add (by bv_omega) (by bv_omega)) _ _

/-- Fewer heights. -/
theorem HeightsAt.next (rows : HeightsAt b hs i m) : HeightsAt b hs (i + 1) m :=
  fun k le lt => rows k (by omega) lt

/-- Changes elsewhere keep the array. -/
theorem HeightsAt.keep {r : Word × Nat} (rows : HeightsAt b hs i m) (small : hs.length < 2 ^ 61)
    (changes : Changes [r] m heap) (gap : Apart r (b, 4 * hs.length)) : HeightsAt b hs i heap :=
  fun k le lt => by
    rw [read_changes changes (clear_cons (gap.mono_right (height_part lt small)) clear_nil),
      rows k le lt]

/-- A vector of heights at `a` with its entries at `b`. The caller owns the
entries. -/
structure HeightTable (p : Permissions) (a b : Word) (hs : List Nat) (m : Memory) : Prop where
  /-- The header of the vector. -/
  header : Shown p.readable 8 (a, 16)
  /-- The start of the entries. -/
  first : readLE m a 8 = b
  /-- The end of the entries. -/
  last : readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (4 * hs.length)
  /-- The entries are in the lower half of the addresses. -/
  room : b.toNat + 4 * hs.length < 2 ^ 63
  /-- The entries can be written. -/
  own : Owned p.readable p.writable 4 (b, 4 * hs.length)
  /-- The header is elsewhere. -/
  apart : Apart (b, 4 * hs.length) (a, 16)
  /-- The heights. -/
  values : HeightsAt b hs 0 m

/-- Changes elsewhere keep the vector. -/
theorem HeightTable.keep {r : Word × Nat} (table : HeightTable p a b hs m)
    (changes : Changes [r] m heap) (one : Apart r (a, 16)) (two : Apart r (b, 4 * hs.length)) :
    HeightTable p a b hs heap := by
  have small : hs.length < 2 ^ 61 := by
    have := table.room
    omega
  have start : Part (a, 8) (a, 16) := part_at At.base At.base (by decide)
  have stop : Part (a + 8#64, 8) (a, 16) := part_at At.add At.base (by decide)
  exact { table with
    first := (read_changes changes (clear_cons (one.mono_right start) clear_nil)).trans table.first
    last := (read_changes changes (clear_cons (one.mono_right stop) clear_nil)).trans table.last
    values := table.values.keep small changes two }

end BtcLean.Impl.ISA.RV64.Chain
