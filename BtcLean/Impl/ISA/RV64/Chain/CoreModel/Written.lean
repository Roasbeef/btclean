import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Bytes in the memory of the model

  Checked claims:
  * `Written.left`, `Written.after`: the parts of the bytes.
  * `Written.number`, `Written.short`, `Written.long`, `Written.spells`: numbers and byte
    strings have their values.
  * `Written.shown`: the program may read the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory has these bytes at `a`. -/
structure Written (m : Memory) (a : Nat) (bytes : List (BitVec 8)) : Prop where
  /-- The address is not null. -/
  some : 0 < a
  /-- The addresses of the bytes have at most 47 bits. -/
  fits : a + bytes.length ≤ 2 ^ 47
  /-- The contents. -/
  same : ∀ j (h : j < bytes.length), m (BitVec.ofNat 64 (a + j)) = bytes[j]

/-- A number of `n` bytes, least significant first. -/
def le (n v : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))

/-- A number has the stated length. -/
@[simp] theorem le_length {n v : Nat} : (le n v).length = n := by simp [le]

variable {m : Memory} {a n v al : Nat} {l l' : List (BitVec 8)} {bytes : List UInt8}

/-- The first part of the bytes. -/
theorem Written.left (h : Written m a (l ++ l')) : Written m a l := by
  refine ⟨h.some, by have := h.fits; rw [List.length_append] at this; omega, fun j lt => ?_⟩
  have := h.same j (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left lt] at this

/-- The rest behind a part of known size. -/
theorem Written.after (h : Written m a (l ++ l')) (size : l.length = n) :
    Written m (a + n) l' := by
  subst size
  refine ⟨by have := h.some; omega, by have := h.fits; rw [List.length_append] at this; omega,
    fun j lt => ?_⟩
  have := h.same (l.length + j) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_right (by omega), ← Nat.add_assoc,
    getElem_congr_idx (Nat.add_sub_cancel_left ..)] at this

/-- The address as a word. -/
theorem Written.address (h : Written m a l) : (BitVec.ofNat 64 a).toNat = a := by
  have := h.fits
  rw [BitVec.toNat_ofNat]
  omega

/-- The program may read the bytes. -/
theorem Written.shown (h : Written m a l) (even : a % al = 0) (small : n ≤ l.length) :
    Shown access.readable al (BitVec.ofNat 64 a, n) := by
  have at_ := h.address
  have fits := h.fits
  have some := h.some
  refine ⟨by rwa [at_], by dsimp only; omega, fun i lt => ?_⟩
  dsimp only at lt
  have at_ : (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a + i := by
    rw [BitVec.toNat_add, at_, BitVec.toNat_ofNat]
    omega
  refine ⟨at_.trans_lt (by omega), fun zero => ?_⟩
  have : (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = 0 := congrArg BitVec.toNat zero
  omega

/-- The bytes have the value of the number. -/
theorem Written.number (h : Written m a (le n v)) (small : n ≤ 8) (lt : v < 2 ^ (8 * n)) :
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

/-- A number of 32 bits. -/
theorem Written.short {x : UInt32} (h : Written m a (le 4 x.toNat)) :
    readLE m (BitVec.ofNat 64 a) 4 = x.toBitVec.setWidth 64 := by
  refine (h.number (by decide) x.toNat_lt).trans (BitVec.eq_of_toNat_eq ?_)
  have := x.toNat_lt
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rfl

/-- The bytes of a long number. -/
theorem Written.long (h : Written m a (le n v)) :
    Symbolic.number m (BitVec.ofNat 64 a) n = v % 256 ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    have split : le (n + 1) v = le n v ++ [BitVec.ofNat 8 (v >>> (8 * n))] := by
      simp [le, List.range_succ]
    rw [split] at h
    have byte := (h.after le_length).same 0 (by simp)
    rw [Nat.add_zero, List.getElem_singleton, BitVec.ofNat_add] at byte
    rw [Symbolic.number, ih h.left, byte, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_mul, Nat.pow_succ 256 n, Nat.mod_mul]
    ring

/-- A byte string. -/
theorem Written.spells (h : Written m a (bytes.map UInt8.toBitVec)) :
    Spells (BitVec.ofNat 64 a) bytes m := fun j lt => by
  have := h.same j (by simpa using lt)
  rwa [List.getElem_map, BitVec.ofNat_add] at this

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
