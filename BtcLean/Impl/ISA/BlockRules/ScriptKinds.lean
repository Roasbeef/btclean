import BtcLean.Impl.ISA.BlockRules.SigOpTests
import BtcLean.Script.Spend.WitnessProgram

/-!
  # How a compiler tests the form of a script

  Checked claims:
  * `size_test`, `rest_test`: the two tests of a length for a witness program.
  * `program_some`, `program_none`: the witness program of a script.
  * `version_zero`, `version_value`: the version of a program in a register.
  * `hash_script`: the script of a payment to a script hash.
  * `byte_test`: a test of one byte.
  * `length_off`: a length is not this constant.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script

variable {n : Nat} {op size : UInt8} {program script : List UInt8}

/-- A witness program has from 4 to 42 bytes. -/
theorem size_test (small : n < 2 ^ 31) :
    38 < (BitVec.ofNat 64 n + 18446744073709551612#64).toNat ↔ ¬(4 ≤ n ∧ n ≤ 42) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The second byte is the length of the rest. -/
theorem rest_test (four : 4 ≤ n) (few : n ≤ 42) :
    BitVec.ofNat 64 n + 18446744073709551614#64 = BitVec.ofNat 64 size.toNat ↔
      size.toNat + 2 = n := by
  have low := size.toNat_lt
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The program subtracts `k` from another number. -/
theorem length_off {n k c : Nat} (sum : k + c = 2 ^ 64) (small : n < 2 ^ 63) (low : k < 2 ^ 32)
    (off : n ≠ k) : ¬BitVec.ofNat 64 n + BitVec.ofNat 64 c = 0#64 := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_zero] at this
  omega

/-- A register with one byte has this value. -/
theorem byte_test {k : Nat} (low : k < 256) (b : UInt8) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 b.toNat ↔ b = UInt8.ofNat k := by
  have lt := b.toNat_lt
  rw [← BitVec.toNat_inj, ← UInt8.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    UInt8.toNat_ofNat']
  omega

/-- The version of a script that begins with this opcode. -/
def programVersion (op : UInt8) : Nat := if op = 0 then 0 else op.toNat - 0x50

/-- The script is a witness program. -/
theorem program_some (four : 4 ≤ (op :: size :: program).length)
    (few : (op :: size :: program).length ≤ 42)
    (number : op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60))
    (rest : size.toNat + 2 = (op :: size :: program).length) :
    witnessProgram? (op :: size :: program) = some (programVersion op, program) :=
  ite_eq_left ⟨four, few, number, rest⟩

/-- The script is not a witness program. -/
theorem program_none (no : ¬(4 ≤ (op :: size :: program).length ∧
    (op :: size :: program).length ≤ 42 ∧
    (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) ∧
    size.toNat + 2 = (op :: size :: program).length)) :
    witnessProgram? (op :: size :: program) = none :=
  ite_eq_right no

/-- A witness program is not short or long. -/
theorem program_size (no : ¬(4 ≤ script.length ∧ script.length ≤ 42)) :
    witnessProgram? script = none := by
  match script with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => exact program_none fun ⟨four, few, _⟩ => no ⟨four, few⟩

/-- What a witness program says about its script. -/
theorem program_parts {version : Nat} (is : witnessProgram? script = some (version, program)) :
    ∃ op size, script = op :: size :: program ∧ 4 ≤ script.length ∧ script.length ≤ 42 ∧
      (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) ∧ size.toNat + 2 = script.length ∧
      version = programVersion op := by
  match script with
  | [] => cases is
  | [_] => cases is
  | op :: size :: rest =>
    rw [witnessProgram?] at is
    split at is
    · rename_i all
      cases is
      exact ⟨op, size, rfl, all.1, all.2.1, all.2.2.1, all.2.2.2, rfl⟩
    · cases is

/-- The version is a small number. -/
theorem version_low (number : op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) :
    programVersion op ≤ 16 := by
  unfold programVersion
  split
  · omega
  · rename_i some
    have := number.resolve_left some
    omega

/-- An opcode with the value zero. -/
theorem version_zero (op : UInt8) : BitVec.ofNat 64 op.toNat = 0#64 ↔ op = 0 := by
  have lt := op.toNat_lt
  rw [← BitVec.toNat_inj, ← UInt8.toNat_inj, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_zero, UInt8.toNat_zero]
  omega

/-- The script of a payment to a script hash. -/
theorem hash_script : isPayToScriptHash script = true ↔
    script.length = 23 ∧ script[0]? = some 0xa9 ∧ script[1]? = some 0x14 ∧
      script[22]? = some 0x87 := by
  simp only [isPayToScriptHash, Bool.and_eq_true, beq_iff_eq, and_assoc]

end BtcLean.Impl.ISA.BlockRules
