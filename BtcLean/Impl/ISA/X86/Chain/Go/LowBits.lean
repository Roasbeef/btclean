import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # Tests of the lowest bits of a word on x86-64

  The compiler tests a flag of a byte with an instruction for one byte. The
  theorems about both architectures speak about 64-bit words.

  Checked claims:
  * `low_bits`: some of the lowest eight bits are clear in the byte if and only
    if they are clear in the word.
  * `half_slot` and `byte_slot`: a load of the lowest bytes gives the word with the
    other bits cleared.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The processor tests bits of the lowest byte. -/
theorem low_bits (v : Word) {c : Nat} (small : c < 256) :
    BitVec.setWidth 8 v &&& BitVec.ofNat 8 c = 0#8 ↔ v &&& BitVec.ofNat 64 c = 0#64 := by
  have same : (BitVec.setWidth 8 v &&& BitVec.ofNat 8 c).toNat =
      (v &&& BitVec.ofNat 64 c).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, ← Nat.and_mod_two_pow, Nat.mod_eq_of_lt (a := c) (b := 2 ^ 64) (by omega)]
    exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ small)
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, same]
  rfl

/-- A stored word of four bytes. -/
theorem half_slot (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) >>> 0)) =
      x &&& 0xffffffff#64 := by
  rw [BitVec.ushiftRight_zero, ← BitVec.toNat_inj, BitVec.toNat_and,
    show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth]
  omega

/-- A stored byte. -/
theorem byte_slot (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 x) >>> 0)) =
      x &&& 0xff#64 := by
  rw [BitVec.ushiftRight_zero, ← BitVec.toNat_inj, BitVec.toNat_and,
    show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth]
  omega

end BtcLean.Impl.ISA.X86.Go
