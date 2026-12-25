import BtcLean.Impl.ISA.Core.WitnessShape
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The parts of a witness program

  Core reads the version from the first byte of the script and the length of
  the program from the second one.

  Checked claims:
  * If the reference finds a witness program, the script has these two bytes,
    and the version in Core's encoding is the one of the reference.
  * A witness program is not a script hash.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {code program : List UInt8} {version : Nat}

/-- The first byte is a version opcode. -/
def IsVersion (a : BitVec 8) : Prop := a = 0 ∨ (a - 0x51).toNat ≤ 15

/-- The witness version of an opcode. -/
def opcodeVersion (a : BitVec 8) : Word := if a = 0 then 0 else a.zeroExtend 64 - 80#64

/-- The parts of a witness program. -/
theorem program_parts (some : Script.witnessProgram? code = some (version, program)) :
    ∃ op size, code = op :: size :: program ∧ 4 ≤ code.length ∧ code.length ≤ 42 ∧
      IsVersion op.toBitVec ∧ opcodeVersion op.toBitVec = word version ∧
      size.toBitVec.toNat + 2 = code.length := by
  unfold Script.witnessProgram? at some
  split at some
  · rename_i op size rest
    split at some
    · rename_i good
      obtain ⟨large, small, kind, count⟩ := good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, rfl⟩ := some
      refine ⟨op, size, rfl, large, small, ?_, ?_, count⟩
      · rcases kind with rfl | range
        · exact .inl rfl
        · refine .inr ?_
          have value : op.toBitVec.toNat = op.toNat := rfl
          rw [BitVec.toNat_sub, value]
          change (2 ^ 8 - 81 + op.toNat) % 2 ^ 8 ≤ 15
          omega
      · by_cases zero : op = 0
        · subst zero
          rfl
        · have range := kind.resolve_left zero
          have other : op.toBitVec ≠ 0 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
          rw [opcodeVersion, ite_eq_right other, ite_eq_right zero]
          apply BitVec.eq_of_toNat_eq
          have value : op.toBitVec.toNat = op.toNat := rfl
          have small := op.toNat_lt
          rw [BitVec.toNat_sub, X86.Counts.value (by omega)]
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
    · simp at some
  · simp at some

/-- The version is at most 16. -/
theorem version_small (some : Script.witnessProgram? code = some (version, program)) :
    version ≤ 16 := by
  unfold Script.witnessProgram? at some
  split at some
  · split at some
    · rename_i good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, -⟩ := some
      split
      · omega
      · have := good.2.2.1.resolve_left ‹_›
        omega
    · simp at some
  · simp at some

/-- A witness program is not a script hash. -/
theorem program_notHash {code : List UInt8}
    (some : Script.witnessProgram? code = some (version, program)) :
    Script.isPayToScriptHash code = false := by
  obtain ⟨op, size, rfl, -, -, kind, -⟩ := program_parts some
  by_contra yes
  rw [Bool.not_eq_false] at yes
  simp only [Script.isPayToScriptHash, List.getElem?_cons_zero, Bool.and_eq_true, beq_iff_eq,
    Option.some.injEq] at yes
  obtain rfl : op = 0xa9 := by tauto
  revert kind
  unfold IsVersion
  decide

end BtcLean.Impl.ISA.Core
