import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Values as bytes in the memory of the model

  An object of Core has a record of a fixed size. The record may point to data in another
  place. This module writes down the bytes of both parts, so that a predicate for the object
  can hold for each value.

  Checked claims:
  * `Holds.number`, `Holds.spells`: numbers and byte strings have their values.
  * `Coded.vector`: the bytes of a vector satisfy `VectorAt` if the bytes of its elements
    satisfy their predicate.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A number of `n` bytes, least significant first. -/
def le (n v : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))

/-- Bytes that end at a multiple of eight. -/
def padded (bytes : List UInt8) : List (BitVec 8) :=
  bytes.map UInt8.toBitVec ++ List.replicate ((8 - bytes.length % 8) % 8) 0

/-- The memory has these bytes at `a`, below its writable part. -/
structure Holds (m : Memory) (a : Nat) (bytes : List (BitVec 8)) : Prop where
  /-- The address is not null. -/
  some : 0 < a
  /-- The bytes lie in the lower part. -/
  low : a + bytes.length ≤ high
  /-- The contents. -/
  same : ∀ j (h : j < bytes.length), m (BitVec.ofNat 64 (a + j)) = bytes[j]

variable {m : Memory} {a c n v al : Nat} {l l' : List (BitVec 8)} {bytes : List UInt8}
  {α : Type} {R : Word → α → Memory → Prop}

/-- The first part of the bytes. -/
theorem Holds.left (h : Holds m a (l ++ l')) : Holds m a l := by
  refine ⟨h.some, by have := h.low; rw [List.length_append] at this; omega, fun j lt => ?_⟩
  have := h.same j (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left lt] at this

/-- The rest of the bytes. -/
theorem Holds.right (h : Holds m a (l ++ l')) : Holds m (a + l.length) l' := by
  refine ⟨by have := h.some; omega, by have := h.low; rw [List.length_append] at this; omega,
    fun j lt => ?_⟩
  have := h.same (l.length + j) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_right (by omega), ← Nat.add_assoc,
    getElem_congr_idx (Nat.add_sub_cancel_left ..)] at this

/-- The rest behind a part of known size. -/
theorem Holds.after (h : Holds m a (l ++ l')) (size : l.length = n) : Holds m (a + n) l' :=
  size ▸ h.right

/-- The address as a word. -/
theorem Holds.address (h : Holds m a l) : (BitVec.ofNat 64 a).toNat = a := by
  have := h.low
  have : high < 2 ^ 64 := by decide
  rw [BitVec.toNat_ofNat]
  omega

/-- The program never writes the bytes. -/
theorem Holds.given (h : Holds m a l) (even : a % al = 0) (le_ : n ≤ l.length) :
    Given access al (BitVec.ofNat 64 a, n) := by
  have := h.address
  refine given_low (by rwa [this]) (by rw [this]; exact h.some) ?_
  have := h.low
  omega

/-- A number has the stated length. -/
@[simp] theorem le_length : (le n v).length = n := by simp [le]

/-- The bytes have the value of the number. -/
theorem Holds.number (h : Holds m a (le n v)) (small : n ≤ 8) (lt : v < 2 ^ (8 * n)) :
    readLE m (BitVec.ofNat 64 a) n = BitVec.ofNat 64 v := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [readLE_bit _ _ small, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  by_cases inner : i < 8 * n
  · have := h.same (i / 8) (by rw [le_length]; omega)
    rw [decide_eq_true inner, Bool.true_and, Tokenizer.word, ← BitVec.ofNat_add, this]
    simp only [le, List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat,
      Nat.testBit_shiftRight, Nat.div_add_mod, decide_eq_true (show i % 8 < 8 by omega),
      Bool.true_and]
  · rw [decide_eq_false inner, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega)))).symm

/-- Padded bytes end at a multiple of eight. -/
theorem padded_even (bytes : List UInt8) : (padded bytes).length % 8 = 0 := by
  simp only [padded, List.length_append, List.length_map, List.length_replicate]
  omega

/-- A byte string. -/
theorem Holds.spells (h : Holds m a (bytes.map UInt8.toBitVec)) :
    Spells (BitVec.ofNat 64 a) bytes m := fun j lt => by
  have := h.same j (by simpa using lt)
  rwa [List.getElem_map, BitVec.ofNat_add] at this

/-- The records of a list whose data starts at `c`. -/
def heads (head body : Nat → α → List (BitVec 8)) : Nat → List α → List (BitVec 8)
  | _, [] => []
  | c, x :: xs => head c x ++ heads head body (c + (body c x).length) xs

/-- The data that the records point to. -/
def bodies (body : Nat → α → List (BitVec 8)) : Nat → List α → List (BitVec 8)
  | _, [] => []
  | c, x :: xs => body c x ++ bodies body (c + (body c x).length) xs

/-- The bytes for the predicate `R`. The functions take the address of the data. -/
structure Coded (α : Type) (R : Word → α → Memory → Prop) where
  /-- The size of a record. -/
  size : Nat
  /-- The record. -/
  head : Nat → α → List (BitVec 8)
  /-- The data. -/
  body : Nat → α → List (BitVec 8)
  /-- Each record has this size. -/
  head_length : ∀ c x, (head c x).length = size
  /-- Records end at a multiple of eight. -/
  size_even : size % 8 = 0
  /-- So does the data. -/
  body_even : ∀ c x, (body c x).length % 8 = 0
  /-- The bytes satisfy the predicate. -/
  holds : ∀ {m a c x}, a % 8 = 0 → c % 8 = 0 → Holds m a (head c x) → Holds m c (body c x) →
    R (BitVec.ofNat 64 a) x m

/-- The size of the records. -/
theorem Coded.heads_length (k : Coded α R) (xs : List α) (c : Nat) :
    (heads k.head k.body c xs).length = k.size * xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [heads, List.length_append, k.head_length, ih, List.length_cons]; ring

/-- The data ends at a multiple of eight. -/
theorem Coded.bodies_even (k : Coded α R) (xs : List α) (c : Nat) :
    (bodies k.body c xs).length % 8 = 0 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have := ih (c + (k.body c x).length)
    have := k.body_even c x
    rw [bodies, List.length_append]
    omega

/-- The records and their data. -/
theorem Coded.rows (k : Coded α R) (xs : List α) (ha : a % 8 = 0) (hc : c % 8 = 0)
    (first : Holds m a (heads k.head k.body c xs)) (second : Holds m c (bodies k.body c xs)) :
    Rows access R k.size (BitVec.ofNat 64 a) xs m := by
  induction xs generalizing a c with
  | nil => trivial
  | cons x xs ih =>
    have := k.body_even c x
    have := k.size_even
    refine ⟨k.holds ha hc first.left second.left, ?_⟩
    rw [← BitVec.ofNat_add]
    exact ih (by omega) (by omega) (first.after (k.head_length c x)) second.right

/-- The header of a vector whose elements start at `c` and end at `e`. -/
def vectorHead (c e : Nat) : List (BitVec 8) := le 8 c ++ (le 8 e ++ le 8 e)

/-- It has 24 bytes. -/
theorem vectorHead_length (c e : Nat) : (vectorHead c e).length = 24 := by simp [vectorHead]

/-- A vector. -/
def Coded.vector (k : Coded α R) : Coded (List α) (VectorAt access R k.size) where
  size := 24
  head c xs := vectorHead c (c + k.size * xs.length)
  body c xs := heads k.head k.body (c + k.size * xs.length) xs ++
    bodies k.body (c + k.size * xs.length) xs
  head_length c xs := vectorHead_length _ _
  size_even := rfl
  body_even c xs := by
    have := k.bodies_even xs (c + k.size * xs.length)
    have : k.size * xs.length % 8 = 0 := by rw [Nat.mul_mod, k.size_even]; simp
    rw [List.length_append, k.heads_length]
    omega
  holds {m a c xs} ha hc first second := by
    have wide : high < 2 ^ 63 := by decide
    have room := second.left.low
    rw [k.heads_length] at room
    have even : k.size * xs.length % 8 = 0 := by rw [Nat.mul_mod, k.size_even]; simp
    refine ⟨first.given ha (vectorHead_length _ _).ge, BitVec.ofNat 64 c,
      first.left.number (by decide) (by omega), ?_, ?_,
      k.rows xs hc (by omega) second.left (second.after (k.heads_length _ _))⟩
    · rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact (first.after le_length).left.number (by decide) (by omega)
    · rw [second.address]
      omega

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
