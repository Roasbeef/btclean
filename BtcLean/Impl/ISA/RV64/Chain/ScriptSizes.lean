import BtcLean.Impl.ISA.RV64.Chain.RowWords
/-!
# Words for the sizes of scripts

The size field of a script has 32 bits. It counts 29 more than the contents if
the contents lie in a block. The functions compare addresses in the script with
its end.

Checked claims:

* `sext_word`: a size survives the instructions that extend 32 bits.
* `size_word`: the code gets the size of contents in a block.
* `ends_apart`, `walk_empty`: a walk is at the end of a script exactly when no
  byte is left.
* `size_field`: a stored size field has its value.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {b ptr : Word} {rest : List UInt8}

/-- A small number survives a round trip through 32 bits. -/
theorem sext_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega]
  exact signed_small small

/-- Only an empty range ends at its start. -/
theorem ends_apart {n : Nat} (some : 0 < n) (small : n < 2 ^ 64) :
    ¬b + BitVec.ofNat 64 n = b := fun eq => by
  have := offsets_ne (b := b) some small
  rw [BitVec.add_zero] at this
  exact this eq.symm

/-- The end of the bytes in front tells whether there are any. -/
theorem walk_empty (room : ptr.toNat + rest.length < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 rest.length).toNat ≤ ptr.toNat ↔ rest = [] := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← List.length_eq_zero_iff]
  omega

/-- The size of contents in a block. -/
theorem size_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (n + 29) + 18446744073709551587#64)) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 29 + 18446744073709551587#64 = 0#64 by decide, BitVec.add_zero]
  exact sext_word small

/-- A word with a size field. -/
theorem size_field {n : Nat} (small : n < 2 ^ 30) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) >>> 0)) =
      BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) := by
  have fit : (if n ≤ 28 then n else n + 29) < 2 ^ 32 := by split <;> omega
  generalize (if n ≤ 28 then n else n + 29) = k at fit
  rw [BitVec.ushiftRight_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Chain
