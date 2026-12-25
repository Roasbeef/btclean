import BtcLean.Impl.ISA.Direct

/-!
  # The numbers of a stack method

  The methods of btcd's script stack count items and slots in 64-bit words and
  keep a loop counter in 32 bits. The compiled code computes the same numbers on
  both architectures.

  Checked claims:
  * Lengths, indexes and loop counters stay exact, because they are far below
    the limits of the registers.
-/

namespace BtcLean.Impl.ISA.StackWords

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An index as a 64-bit number. -/
theorem index_word {v : Word} {n : Nat} (index : (v.truncate 32).toInt = n) :
    (v.truncate 32).signExtend 64 = word n := by
  rw [BitVec.signExtend, index, word, BitVec.ofInt_natCast]

/-- The difference of two numbers of slots. -/
theorem count_sub (n k : Nat) : word (n + k) - word n = word k := by
  rw [word, word, word, BitVec.ofNat_add]; bv_omega

/-- Two small numbers are equal if their words are. -/
theorem word_inj {a b : Nat} (left : a < 2 ^ 63) (right : b < 2 ^ 63) :
    word a = word b ↔ a = b := by
  refine ⟨fun same => ?_, congrArg _⟩
  have value := congrArg BitVec.toNat same
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at value
  omega

/-- The sign of a negative difference selects every bit. The code uses it to
keep an address inside the array. -/
theorem mask {a b : Nat} (less : a < b) (small : b < 2 ^ 31) (v : Word) :
    (word a - word b).sshiftRight 63 &&& v = v := by
  have neg : (word a - word b).slt 0 := by
    have ha : word a < 0x80000000#64 := by rw [BitVec.lt_def, word, BitVec.toNat_ofNat]; simp; omega
    have hb : word b < 0x80000000#64 := by rw [BitVec.lt_def, word, BitVec.toNat_ofNat]; simp; omega
    have hl : word a < word b := by
      rw [BitVec.lt_def, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    bv_decide
  bv_decide

/-- The same choice with a negated positive number. -/
theorem negated {a : Nat} (some' : 0 < a) (small : a < 2 ^ 31) (v : Word) :
    (-word a).sshiftRight 63 &&& v = v := by
  have eq := mask some' small v
  rwa [show word 0 - word a = -word a from BitVec.zero_sub _] at eq

/-- A small number as a signed 32-bit number. -/
theorem count_int {k : Nat} (small : k < 2 ^ 31) : (BitVec.ofNat 32 k).toInt = k := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- A small number is the same with 32 and with 64 bits. -/
theorem count_wide {k : Nat} (small : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).signExtend 64 = word k := by
  rw [BitVec.signExtend, count_int small, word, BitVec.ofInt_natCast]

/-- The low half of a number that was loaded with its sign. -/
theorem low_wide (v : BitVec 32) : (v.signExtend 64 : Word).setWidth 32 = v := by
  bv_decide

/-- A small number as a signed 64-bit number. -/
theorem word_int {k : Nat} (small : k < 2 ^ 63) : (word k).toInt = k := by
  rw [word, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- A 4-byte store keeps the low half of a word. -/
theorem read_low (v a : Word) (q : Memory) :
    readLE (storeLE 4 q a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have off (i : Nat) (hi : i < 4) : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [readLE, storeLE, off 0 (by decide), off 1 (by decide), off 2 (by decide),
    off 3 (by decide), Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  bv_decide

/-- The counter of a loop goes down by one. -/
theorem count_down (k : Nat) :
    ((BitVec.ofNat 32 (k + 1)).zeroExtend 64 - 1).truncate 32 = BitVec.ofNat 32 k := by
  simp only [BitVec.ofNat_add]
  bv_decide

/-- The same for a counter that the code loads with its sign. -/
theorem signed_down (k : Nat) :
    ((((BitVec.ofNat 32 (k + 1)).zeroExtend 64 : Word).truncate 32).signExtend 64
      + -1).truncate 32 = BitVec.ofNat 32 k := by
  simp only [BitVec.ofNat_add]
  bv_decide

/-- The last of `n` indexes. -/
theorem last_low {v : Word} {n : Nat} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (v + -1).truncate 32 = BitVec.ofNat 32 (n - 1) := by
  have eq : BitVec.ofNat 32 (n - 1) = BitVec.ofNat 32 n - 1 := by bv_omega
  rw [eq, ← count]
  bv_decide

/-- A counter in a register goes down by one. -/
theorem less_low {v : Word} {k : Nat} (count : v.truncate 32 = BitVec.ofNat 32 (k + 1)) :
    (v - 1).truncate 32 = BitVec.ofNat 32 k := by
  have eq : BitVec.ofNat 32 k = BitVec.ofNat 32 (k + 1) - 1 := by bv_omega
  rw [eq, ← count]
  bv_decide

/-- The length after a push. -/
theorem next_count (n : Nat) : word n + 1 = word (n + 1) := (BitVec.ofNat_add n 1).symm

end BtcLean.Impl.ISA.StackWords
