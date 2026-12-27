import BtcLean.Impl.ISA.Core.CacheTableFields

/-!
  # The eight places of an entry

  The hash functions of the cuckoo table read the entry as eight 32-bit words.
  Each word times the number of entries gives a 64-bit product, and its upper
  half is the index of a place. The code keeps the eight indices in an array on
  the stack. The proofs need only that each index lies in the table.

  Checked claims:
  * The upper half of such a product is less than the number of entries.
  * The array survives writes that miss it and grows with each new index.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first `n` of the 32-bit words at `a` are indices of a table with
`size` entries. -/
def Locs (size : Nat) (a : Word) (n : Nat) (m : Memory) : Prop :=
  ∀ k < n, (readLE m (a + word (4 * k)) 4).toNat < size

variable {size n k : Nat} {a b v x : Word} {m heap : Memory} {rs : List (Word × Nat)}

/-- A read of four bytes gives a 32-bit value. -/
theorem read_four (m : Memory) (a : Word) : (readLE m a 4).toNat < 2 ^ 32 := by
  have h : readLE m a 4 = readLE m a 4 &&& 0xffffffff#64 := by
    simp only [readLE]
    bv_decide
  rw [h, BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- A read of one byte gives a value below 256. -/
theorem read_byte (m : Memory) (a : Word) : (readLE m a 1).toNat < 256 := by
  have : readLE m a 1 < 256#64 := by
    simp only [readLE]
    bv_decide
  exact this

/-- The upper half of the product of a 32-bit word and the number of entries. -/
theorem scaled (small : size < 2 ^ 31) (pos : 0 < size) (short : x.toNat < 2 ^ 32) :
    ((x * word size) >>> 32).toNat < size := by
  have value : (word size).toNat = size := by rw [word, BitVec.toNat_ofNat]; omega
  have below : x.toNat * size < 2 ^ 32 * size := Nat.mul_lt_mul_of_pos_right short pos
  have fits : x.toNat * size < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, value, Nat.mod_eq_of_lt fits,
    Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul below

/-- A store of four bytes is read back. -/
private theorem read_after (m : Memory) (a v : Word) (short : v.toNat < 2 ^ 32) :
    readLE (storeLE 4 m a v) a 4 = v := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h : readLE (storeLE 4 m a v) a 4 = v &&& 0xffffffff#64 := by
    simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
    bv_decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt short)

/-- The two halves of a store of eight bytes. -/
private theorem read_halves (m : Memory) (a v : Word) :
    readLE (storeLE 8 m a v) a 4 = v &&& 0xffffffff#64 ∧
      readLE (storeLE 8 m a v) (a + BitVec.ofNat 64 4) 4 = v >>> 32 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, BitVec.add_assoc,
    ← BitVec.ofNat_add, addr, Nat.reduceAdd, ↓reduceIte]
  constructor <;> bv_decide

/-- An array without indices. -/
theorem Locs.nil : Locs size a 0 m := fun _ lt => absurd lt (Nat.not_lt_zero _)

/-- The indices survive changes of other ranges. -/
theorem Locs.after (h : Locs size a n m) (keep : Changes rs m heap) (miss : Clear rs a (4 * n)) :
    Locs size a n heap := by
  intro k lt
  rw [keep.read (miss.field (4 * k) 4 (by omega))]
  exact h k lt

/-- They survive a store outside the array. -/
theorem Locs.skip {w : Nat} (h : Locs size a n m) (gap : DisjointRead b w a (4 * n)) :
    Locs size a n (storeLE w m b v) := fun k lt => by
  rw [DisjointRead.read_store (gap.field (4 * k) 4 (by omega))]
  exact h k lt

/-- A store at the end of the array adds an index. -/
theorem Locs.push (h : Locs size a n m) (few : n < 8) (at_ : b = a + word (4 * n))
    (small : v.toNat < size) (bound : size < 2 ^ 31) : Locs size a (n + 1) (storeLE 4 m b v) := by
  subst at_
  intro k lt
  by_cases last : k = n
  · subst last
    rw [read_after m _ v (by omega)]
    exact small
  have gap : DisjointRead (a + word (4 * n)) 4 (a + word (4 * k)) 4 := by
    refine .atOffsets a fun i => ?_
    have := i.isLt
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [DisjointRead.read_store gap]
  exact h k (by omega)

/-- A store of eight bytes at the end of the array adds two indices. -/
theorem Locs.pair (h : Locs size a n m) (few : n < 7) (at_ : b = a + word (4 * n))
    (low : (v &&& 0xffffffff#64).toNat < size) (high : (v >>> 32).toNat < size) :
    Locs size a (n + 2) (storeLE 8 m b v) := by
  subst at_
  intro k lt
  by_cases last : k = n
  · subst last
    rw [(read_halves m _ v).1]
    exact low
  by_cases last : k = n + 1
  · subst last
    have shape : a + word (4 * (n + 1)) = a + word (4 * n) + BitVec.ofNat 64 4 := by
      rw [BitVec.add_assoc]
      exact congrArg (a + ·) (by rw [word, Nat.mul_succ, BitVec.ofNat_add])
    rw [shape, (read_halves m _ v).2]
    exact high
  have gap : DisjointRead (a + word (4 * n)) 8 (a + word (4 * k)) 4 := by
    refine .atOffsets a fun i => ?_
    have := i.isLt
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [DisjointRead.read_store gap]
  exact h k (by omega)

end BtcLean.Impl.ISA.Core
