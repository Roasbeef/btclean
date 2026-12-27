import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Script.Spend.WitnessProgram

/-!
# Words in Core's witness program test

A witness program has 4 to 42 bytes: an opcode for a number up to 16 and one
push of all other bytes. The code tests this with differences of 32-bit words.

Checked claims:

* `opcode_distance`, `opcode_number`: the test for `OP_1` to `OP_16` and the
  version of such an opcode.
* `program_field`: the test of the size field for contents in a block.
* `program_zero`, `program_other`, `program_size`: the Lean rule in the cases of
  the code.
* `program_rest`: a program is the script without its first two bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script

variable {bytes program : List UInt8} {v : Nat}

/-- Small numbers with the same word are the same. -/
theorem ofNat_same {a b : Nat} (one : a < 2 ^ 64) (two : b < 2 ^ 64)
    (eq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat eq
  rwa [toNat_small one, toNat_small two] at this

/-- The distance of a byte from the opcode of the number 1, modulo 256. -/
theorem opcode_distance {n : Nat} (byte : n < 256) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 18446744073709551535#64)) &&&
      255#64).toNat ≤ 15 ↔ 0x51 ≤ n ∧ n ≤ 0x60 := by
  revert n
  decide +kernel

/-- The number that an opcode pushes. -/
theorem opcode_number {n : Nat} (low : 0x51 ≤ n) (high : n ≤ 0x60) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 18446744073709551536#64)) =
      BitVec.ofNat 64 (n - 0x50) := by
  have := (by decide +kernel : ∀ n ≤ 0x60, 0x51 ≤ n → BitVec.signExtend 64 (BitVec.setWidth 32
    (BitVec.ofNat 64 n + 18446744073709551536#64)) = BitVec.ofNat 64 (n - 0x50))
  exact this n high low

/-- The test of the size field for contents in a block. -/
theorem program_field {n : Nat} (small : n < 2 ^ 30) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 29) +
      18446744073709551583#64))).toNat ≤ 38 ↔ 4 ≤ n ∧ n ≤ 42 := by
  by_cases four : 4 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le four
    rw [show BitVec.ofNat 64 (4 + k + 29) + 18446744073709551583#64 = BitVec.ofNat 64 k by
      rw [show 4 + k + 29 = k + 33 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _, sext_word (by omega), toNat_small (by omega)]
    omega
  · have : n < 4 := by omega
    have := (by decide +kernel : ∀ n < 4, ¬(BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (n + 29) + 18446744073709551583#64))).toNat ≤ 38) n this
    exact iff_of_false this fun h => four h.1

/-- The size of a program that has the size `n` in the script. -/
theorem program_length (len : UInt8) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 len.toNat + 2#64)) =
      BitVec.ofNat 64 (len.toNat + 2) := by
  have := len.toNat_lt
  rw [show BitVec.ofNat 64 len.toNat + 2#64 = BitVec.ofNat 64 (len.toNat + 2) from
    (BitVec.ofNat_add ..).symm]
  exact sext_word (by omega)

/-- A script of 4 to 42 bytes that starts with `OP_0`. -/
theorem program_zero {len : UInt8} {rest : List UInt8} (low : 4 ≤ (0 :: len :: rest).length)
    (high : (0 :: len :: rest).length ≤ 42) : witnessProgram? (0 :: len :: rest) =
      if len.toNat + 2 = (0 :: len :: rest).length then some (0, rest) else none := by
  unfold witnessProgram?
  simp only [low, high, true_and, true_or, ↓reduceIte]

/-- A script of 4 to 42 bytes that starts with another opcode. -/
theorem program_other {op len : UInt8} {rest : List UInt8} (other : op ≠ 0)
    (low : 4 ≤ (op :: len :: rest).length) (high : (op :: len :: rest).length ≤ 42) :
    witnessProgram? (op :: len :: rest) =
      if (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) ∧ len.toNat + 2 = (op :: len :: rest).length then
        some (op.toNat - 0x50, rest) else none := by
  unfold witnessProgram?
  simp only [low, high, true_and, other, false_or, ↓reduceIte]

/-- A script of another size is not a witness program. -/
theorem program_size (off : ¬(4 ≤ bytes.length ∧ bytes.length ≤ 42)) :
    witnessProgram? bytes = none := by
  unfold witnessProgram?
  split
  · exact ite_eq_right fun h => off ⟨h.1, h.2.1⟩
  · rfl

/-- A witness program has a version, a size and other bytes. -/
theorem program_shape (four : 4 ≤ bytes.length) : ∃ op size rest, bytes = op :: size :: rest := by
  match bytes, four with
  | op :: size :: rest, _ => exact ⟨op, size, rest, rfl⟩

/-- A witness program is a script without its first two bytes. -/
theorem program_rest (found : witnessProgram? bytes = some (v, program)) :
    4 ≤ bytes.length ∧ bytes.length ≤ 42 ∧ v < 17 ∧ ∃ op len, bytes = op :: len :: program := by
  unfold witnessProgram? at found
  split at found
  · rename_i op size rest
    split at found
    · rename_i h
      obtain ⟨low, high, range, -⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine ⟨low, high, ?_, op, size, rfl⟩
      split
      · decide
      · rcases range with zero | range
        · contradiction
        · omega
    · cases found
  · cases found

end BtcLean.Impl.ISA.RV64.Chain
