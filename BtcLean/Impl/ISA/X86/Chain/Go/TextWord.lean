import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Small numbers in a byte string on x86-64

  The code loads a length of two or four bytes with one instruction.

  Checked claims:
  * `text_byte`, `text_two`, `text_four`: the loaded number in terms of the bytes.
  * `low_same`: the upper bits of a small number are zero.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.Symbolic

variable {G : RV64.Go.Program} {S : Given} {p : Word} {rest : List UInt8} {a b c e : UInt8}

/-- One byte. -/
theorem text_byte (h : Text G S p (a :: rest)) : readLE S.start p 1 = BitVec.ofNat 64 a.toNat := by
  have one : S.start (p + BitVec.ofNat 64 0) = a.toBitVec := h.value 0 (by simp)
  have la := a.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ (by decide), number, number, one, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  omega

/-- A number of two bytes. -/
theorem text_two (h : Text G S p (a :: b :: rest)) :
    readLE S.start p 2 = BitVec.ofNat 64 (a.toNat + 2 ^ 8 * b.toNat) := by
  have one : S.start (p + BitVec.ofNat 64 0) = a.toBitVec := h.value 0 (by simp)
  have two : S.start (p + BitVec.ofNat 64 1) = b.toBitVec := h.value 1 (by simp)
  have la := a.toNat_lt
  have lb := b.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ (by decide)]
  simp only [number, one, two, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  omega

/-- A number of four bytes. -/
theorem text_four (h : Text G S p (a :: b :: c :: e :: rest)) :
    readLE S.start p 4 =
      BitVec.ofNat 64 (a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * e.toNat) := by
  have one : S.start (p + BitVec.ofNat 64 0) = a.toBitVec := h.value 0 (by simp)
  have two : S.start (p + BitVec.ofNat 64 1) = b.toBitVec := h.value 1 (by simp)
  have three : S.start (p + BitVec.ofNat 64 2) = c.toBitVec := h.value 2 (by simp)
  have four : S.start (p + BitVec.ofNat 64 3) = e.toBitVec := h.value 3 (by simp)
  have la := a.toNat_lt
  have lb := b.toNat_lt
  have lc := c.toNat_lt
  have le := e.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ (by decide)]
  simp only [number, one, two, three, four, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  omega

/-- The upper bits of a small number are zero. -/
theorem low_same {n k : Nat} (lt : n < 2 ^ k) (small : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n).setWidth k).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt small]

end BtcLean.Impl.ISA.X86.Go
