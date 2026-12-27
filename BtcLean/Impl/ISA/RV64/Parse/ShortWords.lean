import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # Numbers of 32 bits in registers on RV64

  Checked claims:
  * `short_signed`: the sign extension of a small number is the number.
  * `short_plain`: so is the zero extension.
  * `owned_head`: the program may use the start of its range.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {n k : Nat}

/-- The sign extension of a small number. -/
theorem short_signed (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have low : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, low]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, low, BitVec.toNat_ofNat]

/-- The lower half of a number. -/
theorem short_low : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The zero extension of a small number. -/
theorem short_plain (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The number that `sext.w` gives. -/
theorem short_word (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [short_low, short_signed small]

/-- The program may use the start of its range. -/
theorem owned_head {read write : Word → Prop} {al : Nat} {a : Word}
    (h : Owned read write al (a, n)) (fit : k ≤ n) : Owned read write 1 (a, k) := by
  have := owned_slice h (o := 0) (k := k) (by omega)
  simpa using this

variable {read write : Word → Prop} {a : Word} {r : Word × Nat}

/-- An empty range can be read. -/
theorem shown_none : Shown read 1 (a, 0) :=
  ⟨Nat.mod_one _, a.isLt.le, fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- An empty range can be used. -/
theorem owned_none : Owned read write 1 (a, 0) :=
  ⟨shown_none, a.isLt.le, fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- An empty range is part of every range. -/
theorem part_none : Part (a, 0) r := fun _ no => absurd no (Nat.not_lt_zero _)

/-- An empty range is apart from every range. -/
theorem none_apart : Apart (a, 0) r := fun _ no => absurd no (Nat.not_lt_zero _)

/-- Every range is apart from an empty one. -/
theorem apart_none : Apart r (a, 0) := fun _ _ no => absurd no (Nat.not_lt_zero _)

/-- Bytes that arrived one by one. -/
theorem copy_reads {m heap : Memory} {b : Word}
    (h : ∀ i < n, readLE heap (a + BitVec.ofNat 64 i) 1 = readLE m (b + BitVec.ofNat 64 i) 1) :
    Copy m heap a b n := fun i lt => by
  have := congrArg (BitVec.setWidth 8) (h i lt)
  simpa [readLE] using this

/-- A field that arrived. -/
theorem copy_field {m heap : Memory} {b : Word} (small : k ≤ 8)
    (h : readLE heap a k = readLE m b k) : Copy m heap a b k := fun i lt => by
  have one := readLE_byte heap a small lt
  have two := readLE_byte m b small lt
  rw [h] at one
  exact one.symm.trans two

/-- A byte that was loaded and stored. -/
theorem byte_back {m : Memory} :
    BitVec.setWidth 64 (BitVec.setWidth 8 (readLE m a 1 >>> 0)) = readLE m a 1 := by
  simp [readLE]

/-- A half word that was loaded with its sign and stored. -/
theorem half_back {m : Memory} :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m a 4)) >>> 0)) = readLE m a 4 := by
  conv_rhs => rw [← readLE_half m a]
  generalize readLE m a 4 = w
  bv_decide

/-- The end of row `i` is the end of the block just when it is the last row. -/
theorem row_last {b : Word} {s i n : Nat} (pos : 0 < s) (lt : i < n)
    (low : b.toNat + s * n < 2 ^ 64) :
    b + BitVec.ofNat 64 (s * n) = b + BitVec.ofNat 64 (s * (i + 1)) ↔ n = i + 1 := by
  have le : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s lt
  refine ⟨fun same => ?_, fun same => by rw [same]⟩
  have := congrArg BitVec.toNat same
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_small (by omega), toNat_small (by omega),
    Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt (by omega)] at this
  exact Nat.eq_of_mul_eq_mul_left pos (by omega)

/-- The sum of a number and a constant. -/
theorem word_add : BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) :=
  (BitVec.ofNat_add n k).symm

end BtcLean.Impl.ISA.RV64.Parse
