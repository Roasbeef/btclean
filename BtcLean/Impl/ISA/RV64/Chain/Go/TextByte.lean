import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # One byte of a byte string

  Checked claims:
  * `Text.drop`, `Text.behind`: the rest of a byte string.
  * `Text.byte`: what the instruction `lbu` loads.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE readByte)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {d : Word} {xs rest : List UInt8} {x : UInt8} {n : Nat}

/-- The rest of the bytes from `n` on. -/
theorem Text.drop (h : Text G S d xs) (le : n ≤ xs.length) :
    Text G S (d + BitVec.ofNat 64 n) (xs.drop n) := by
  have size : (xs.take n).length = n := List.length_take_of_le le
  rw [← List.take_append_drop n xs] at h
  have := h.right
  rwa [size] at this

/-- The bytes behind the first one. -/
theorem Text.behind (h : Text G S d (x :: rest)) : Text G S (d + 1#64) rest :=
  Text.right (xs := [x]) h

/-- The first byte. -/
theorem Text.byte (h : Text G S d (x :: rest)) :
    readLE S.start d 1 = BitVec.ofNat 64 x.toNat := by
  have := h.value 0 (by simp)
  rw [show d + BitVec.ofNat 64 0 = d from BitVec.add_zero d] at this
  have lt := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readByte, this, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  rfl

end BtcLean.Impl.ISA.RV64.Go
