import BtcLean.Impl.ISA.Spend.Budgeted
import BtcLean.Impl.ISA.Spend.ReadsNumber
import BtcLean.Impl.ISA.Spend.WitnessRules

/-!
  # Witness programs of every version

  A witness program is one opcode for the version and one push of 2 to 40
  bytes. The interpreter runs this script like any other.

  Checked claims:
  * `witnessProgram_form`: this is the shape of every script that the
    reference takes for a witness program.
  * From the empty stack the script leaves two elements, and the program is
    on top.
  * The script has two tokens, and neither reads a number.
  * `Free.accepted`: the rule accepts every witness for a version that has no
    rule yet, for a version 1 program of another size, and for a version 1
    program inside P2SH.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script
open BtcLean.Script.Interpreter

variable {flags : Script.Flags} {sc : SpendChecker} {program code : List UInt8}
  {witness : List (List UInt8)} {version : Nat} {wrapped : Bool}

/-- The shape of a witness program. -/
theorem witnessProgram_form (shape : witnessProgram? code = some (version, program)) :
    ∃ op : UInt8, code = op :: .ofNat program.length :: program ∧ 2 ≤ program.length ∧
      program.length ≤ 40 ∧ (op = 0 ∨ 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) ∧
      version = if op = 0 then 0 else op.toNat - 0x50 := by
  unfold witnessProgram? at shape
  split at shape
  case h_2 => cases shape
  case h_1 op size rest =>
  split_ifs at shape with good zero
  all_goals
    obtain ⟨large, small, kind, count⟩ := good
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj shape)
    simp only [List.length_cons] at large small count
    have same : size = .ofNat rest.length := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨op, by rw [same], by omega, by omega, kind, by simp [zero]⟩

/-- There are 17 versions. -/
theorem witnessVersion_le (shape : witnessProgram? code = some (version, program)) :
    version ≤ 16 := by
  obtain ⟨op, -, -, -, kind, rfl⟩ := witnessProgram_form shape
  split_ifs with zero
  · exact Nat.zero_le _
  · have := (kind.resolve_left zero).2
    omega

/-- Running the script leaves the program above the pushed version. -/
theorem eval_witnessProgram (shape : witnessProgram? code = some (version, program))
    (checker : SignatureChecker) :
    ∃ item, eval flags .base checker 0 code [] = .ok [program, item] := by
  obtain ⟨op, rfl, low, high, kind, -⟩ := witnessProgram_form shape
  rcases kind with rfl | ⟨above, below⟩
  · have bytes : (0 : UInt8) :: .ofNat program.length :: program = versionZeroScript program := by
      rw [versionZeroScript, pushEncoding_of_length_le (by omega)]
    exact ⟨_, bytes ▸ eval_versionZero flags checker (by omega)⟩
  · exact ⟨_, eval_witnessProgramScript _ _ above below (by omega)⟩

/-- The opcodes of witness programs: data pushes and small numbers. -/
def ProgramOpcode (op : UInt8) : Prop :=
  op.toNat ≤ 0x4e ∨ 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60

/-- Neither kind reads a number. -/
theorem ProgramOpcode.not_readsNumber {op : UInt8} (listed : ProgramOpcode op) :
    ¬ReadsNumber (Opcode.ofByte op) := by
  rcases listed with push | ⟨above, below⟩
  · rw [Opcode.ofByte_of_le push]
    exact id
  · rw [Opcode.ofByte_of_smallNumber above below]
    exact id

/-- The script has two tokens. -/
theorem witnessProgram_budgeted (shape : witnessProgram? code = some (version, program))
    (price : Nat) : Budgeted ProgramOpcode (fun _ => price) ((price + 1) * 2) code := by
  obtain ⟨op, rfl, low, high, kind, -⟩ := witnessProgram_form shape
  have first : Token.read op (.ofNat program.length :: program) =
      some (⟨op, []⟩, .ofNat program.length :: program) := by
    rcases kind with rfl | ⟨above, -⟩
    · simp [Token.read, Token.directPushLength, Token.lengthFieldSize, Serialize.decodeBitVecLE]
    · exact Token.read_of_lt (by omega) _
  have size : (UInt8.ofNat program.length).toNat = program.length := by simp; omega
  have listed : ProgramOpcode op := by
    rcases kind with rfl | small
    · exact .inl (by decide)
    · exact .inr small
  rw [show (price + 1) * 2 = 0 + price + 1 + price + 1 by omega]
  exact .token first listed (.token (read_directPush (by omega)) (.inl (by omega)) .done)

/-- The script fits in one push. -/
theorem witnessProgram_short (shape : witnessProgram? code = some (version, program)) :
    code.length ≤ 520 := by
  obtain ⟨op, rfl, low, high, -⟩ := witnessProgram_form shape
  simp only [List.length_cons]
  omega

/-- A program without a rule under these flags. -/
def Free (flags : Script.Flags) (version : Nat) (program : List UInt8) (wrapped : Bool) : Prop :=
  version ≠ 0 ∧ (flags.taproot = true → ¬(version = 1 ∧ program.length = 32 ∧ wrapped = false))

/-- The rule accepts every witness for it. -/
theorem Free.accepted (free : Free flags version program wrapped) :
    verifyWitnessProgramBy flags sc witness version program wrapped = .ok () := by
  rw [verifyWitnessProgramBy, ite_eq_right free.1]
  by_cases on : flags.taproot = true
  · rw [ite_eq_right (free.2 on)]
  · simp only [on]
    split <;> rfl

end BtcLean.Impl.ISA.Spend
