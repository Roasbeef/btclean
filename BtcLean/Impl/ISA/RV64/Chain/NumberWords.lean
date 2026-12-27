import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # The words of btcd's script numbers

  AddInt64 splits a number into bytes and appends them to a script. The lemmas of this module
  hold for the RV64 code and for the x86-64 code.

  Checked claims:
  * `owned_behind`, `owned_start`, `owned_first`, `shown_front`: a part of a byte array can be
    used like the whole array.
  * `byte_stored`, `byte_loaded`: one byte in memory.
  * `or_byte`, `high_bit`: the sign in the last byte.
  * `low_byte_word`, `next_byte_word`: one step of the loop over the magnitude.
  * `minus_one`, `has_opcode`, `opcode_byte`: numbers with an opcode.
  * `magnitude_word`: the code negates a negative number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory} {n : Nat}

/-- The bytes behind the first one. -/
theorem owned_behind {read write : Word → Prop} {a : Word} {c : Nat}
    (own : Owned read write 1 (a, c)) (le : n + 1 ≤ c) : Owned read write 1 (a + 1#64, n) := by
  have near : ((1#64 : Word) - 0).toNat + n ≤ c := by
    change 1 + n ≤ c
    omega
  exact ⟨⟨Nat.mod_one _, span_of .add .base near own.read⟩, span_of .add .base near own.write⟩

/-- The first bytes. -/
theorem owned_start {read write : Word → Prop} {a : Word} {c : Nat}
    (own : Owned read write 1 (a, c)) (le : n ≤ c) : Owned read write 1 (a, n) := by
  have near : ((0 : Word) - 0).toNat + n ≤ c := by
    change 0 + n ≤ c
    omega
  exact ⟨⟨Nat.mod_one _, span_of .base .base near own.read⟩, span_of .base .base near own.write⟩

/-- The first bytes. -/
theorem shown_front {read : Word → Prop} {a : Word} {c : Nat}
    (own : Shown read 1 (a, c)) (le : n ≤ c) : Shown read 1 (a, n) := by
  have near : ((0 : Word) - 0).toNat + n ≤ c := by
    change 0 + n ≤ c
    omega
  exact ⟨Nat.mod_one _, span_of .base .base near own.read⟩

/-- One stored byte. -/
theorem byte_stored {a w : Word} {x : UInt8} (eq : w.setWidth 8 = x.toBitVec) :
    Symbolic.Bytes (Btcd.RiscV.storeLE 1 m a w) a [x] := by
  intro i lt
  obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
  rw [BitVec.add_zero, Btcd.RiscV.storeLE, BitVec.sub_self]
  exact (ite_eq_left (by decide)).trans eq

/-- One loaded byte. -/
theorem byte_loaded {a : Word} {x : UInt8} (eq : readLE m a 1 = BitVec.ofNat 64 x.toNat) :
    Symbolic.Bytes m a [x] := by
  intro i lt
  obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
  rw [BitVec.add_zero]
  rw [Btcd.RiscV.readByte] at eq
  have := congrArg BitVec.toNat eq
  have small := (m a).isLt
  have small' := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  change (m a).toNat = x.toNat
  omega

/-- The last byte of a negative number has the sign bit. -/
theorem or_byte {x : UInt8} (low : x.toNat < 128) :
    (BitVec.ofNat 64 x.toNat ||| 18446744073709551488#64).setWidth 8 = (x + 128).toBitVec := by
  have all : ∀ i : Fin 256, (i : Nat) < 128 →
      (BitVec.ofNat 64 i ||| 18446744073709551488#64).setWidth 8 = BitVec.ofNat 8 i + 128#8 := by
    decide +kernel
  exact (all ⟨x.toNat, x.toNat_lt⟩ low).trans (by simp)

/-- The last byte of a magnitude leaves room for the sign. -/
theorem high_bit (x : UInt8) : BitVec.ofNat 64 x.toNat &&& 128#64 = 0#64 ↔
    x.toNat < 128 := by
  have all : ∀ i : Fin 256, BitVec.ofNat 64 i &&& 128#64 = 0#64 ↔ (i : Nat) < 128 := by
    decide +kernel
  exact all ⟨x.toNat, x.toNat_lt⟩

/-- The byte that the loop stores. -/
theorem low_byte_word (x : Nat) :
    (BitVec.ofNat 64 x).setWidth 8 = (UInt8.ofNat (x % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change _ = (UInt8.ofNat (x % 256)).toNat
  rw [UInt8.toNat_ofNat']
  omega

/-- The rest of the magnitude. -/
theorem next_byte_word {x : Nat} (lt : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 8 = BitVec.ofNat 64 (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The test for the number -1. -/
theorem minus_one {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    BitVec.ofInt 64 v + 1#64 = 0#64 ↔ v = -1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The test for the numbers from 1 to 16. -/
theorem has_opcode {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    (BitVec.ofInt 64 v + 18446744073709551615#64).toNat ≤ 15 ↔ 1 ≤ v ∧ v ≤ 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The opcode of a small number. -/
theorem opcode_byte {v : Int} (small : v = -1 ∨ (1 ≤ v ∧ v ≤ 16)) :
    (BitVec.ofInt 64 v + 80#64).setWidth 8 = (UInt8.ofNat (v + 80).toNat).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
  change _ = (UInt8.ofNat _).toNat
  rw [UInt8.toNat_ofNat']
  simp only [BitVec.toNat_ofNat]
  omega

/-- The magnitude of the number. -/
theorem magnitude_word {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    (if 0 ≤ v then BitVec.ofInt 64 v else 0#64 - BitVec.ofInt 64 v) =
      BitVec.ofNat 64 v.natAbs := by
  apply BitVec.eq_of_toNat_eq
  split
  · rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega

/-- The first byte of the array. -/
theorem owned_first {read write : Word → Prop} {a : Word}
    (own : Owned read write 1 (a, 5)) : Owned read write 1 (a, 1) := by
  have near : ((0 : Word) - 0).toNat + 1 ≤ 5 := by decide
  exact ⟨⟨Nat.mod_one _, span_of .base .base near own.read⟩, span_of .base .base near own.write⟩

end BtcLean.Impl.ISA.RV64.Chain
