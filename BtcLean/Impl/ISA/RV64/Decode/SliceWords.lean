import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The arithmetic of slices in compiled Go code

  Checked claims:

  * `length_sub`: the difference of two lengths.
  * `count_pos`: a length that is not zero is positive as a Go int.
  * `mask_keep`: compiled code clears the offset of a slice that reaches the
    end of its storage. It does so with a mask. A smaller offset stays as it is.
  * `bytes_owned`, `bytes_shown`: a part of an array of bytes.
  * `split_apart`: the two parts of an array.
  * `text_nil`: there is an empty text at each address.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The difference of two lengths. -/
theorem length_sub {a b : Nat} (le : b ≤ a) (small : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A length that is not zero is positive. -/
theorem count_pos {n : Nat} (pos : 0 < n) (small : n < 2 ^ 63) :
    ¬(BitVec.ofNat 64 n).toInt ≤ 0 := by
  rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The mask keeps an offset below the capacity. -/
theorem mask_keep {a b : Nat} (lt : a < b) (small : b < 2 ^ 63) :
    BitVec.ofNat 64 a &&& (BitVec.ofNat 64 a - BitVec.ofNat 64 b).sshiftRight 63 =
      BitVec.ofNat 64 a := by
  have high : 2 ^ 63 ≤ (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 a - BitVec.ofNat 64 b = d at high
  generalize BitVec.ofNat 64 a = x
  clear lt small
  have high : 0x8000000000000000#64 ≤ d := high
  bv_decide

/-- A part of bytes that can be read. -/
theorem bytes_shown {read : Word → Prop} {a : Word} {al n : Nat} (h : Shown read al (a, n))
    (o k : Nat) (fit : o + k ≤ n) : Shown read 1 (a + BitVec.ofNat 64 o, k) :=
  ⟨Nat.mod_one _, h.read.field o k fit⟩

/-- A part of bytes that the program may write. -/
theorem bytes_owned {read write : Word → Prop} {a : Word} {al n : Nat}
    (h : Owned read write al (a, n)) (o k : Nat) (fit : o + k ≤ n) :
    Owned read write 1 (a + BitVec.ofNat 64 o, k) :=
  ⟨bytes_shown h.toShown o k fit, h.write.field o k fit⟩

/-- The two parts of an array do not meet. -/
theorem split_apart (a : Word) {o k : Nat} (small : o + k ≤ 2 ^ 64) :
    Apart (a, o) (a + BitVec.ofNat 64 o, k) := fun x one two => by
  change (x - a).toNat < o at one
  change (x - (a + BitVec.ofNat 64 o)).toNat < k at two
  bv_omega

/-- The empty text. -/
theorem text_nil {G : Program} {S : Given} (d : Word) : Text G S d [] :=
  ⟨⟨Nat.mod_one _, d.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩,
    fun _ hit => absurd hit (Nat.not_lt_zero _), fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

end BtcLean.Impl.ISA.RV64.Decode
