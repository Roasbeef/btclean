import BtcLean.Impl.ISA.Spend.Disabled
import BtcLean.Impl.ISA.Spend.Invalid
import BtcLean.Impl.ISA.Spend.Underflow

/-!
  # Base opcode failures with an empty stack

  Checked claims:
  * The listed operations occupy one byte and avoid the separator.
  * At any position with room to charge, each operation rejects
    an empty main stack before reading the next instruction.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {code : Nat}

/-- A failing one-byte base opcode and its Core status when the
operation count permits execution on an empty stack. -/
def OpcodeFailure (op : UInt8) (code : Nat) : Prop :=
  ((Opcode.ofByte op).isDisabled = true ∧ code = 16) ∨
  (InvalidOrVerIf op ∧ code = 15) ∨ (op ∈ stackUsers ∧ code = 17) ∨
  (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15)

/-- The operation limit takes priority over the opcode's error. -/
def failureStatus (count : Nat) (op : UInt8) (code : Nat) : Nat :=
  if count = 201 ∧ 96 < op.toNat then 6 else code

/-- These opcodes are single-byte instructions other than OP_CODESEPARATOR. -/
theorem OpcodeFailure.bounds (bad : OpcodeFailure op code) :
    78 < op.toNat ∧ op.toNat ≠ 171 := by
  rcases bad with ⟨disabled, _⟩ | ⟨invalid, _⟩ | ⟨required, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have := disabled_counted disabled
    refine ⟨by omega, ?_⟩
    intro sep
    have eq : op = 171 := UInt8.toNat_inj.mp sep
    subst op
    contradiction
  · exact ⟨invalid.decode.1, invalid.decode.2.1⟩
  · exact stackUser_range required
  · decide
  · decide

/-- With room to charge, these operations fail at any position in
base Script when the main and alternate stacks are still empty. -/
theorem OpcodeFailure.step_error (bad : OpcodeFailure op code)
    (flags : Flags) (checker : SignatureChecker) (script : List UInt8)
    (nextByte pos count : Nat) (room : count < 201 ∨ op.toNat ≤ 96) :
    ∃ err, step ⟨flags, .base, checker, script⟩ ⟨op, []⟩ nextByte
      { ExecState.initial [] 0 with opcodePosition := pos, opCount := count } =
        .error err := by
  let ctx : Context := ⟨flags, .base, checker, script⟩
  let state := fun n => { ExecState.initial [] 0 with opcodePosition := pos, opCount := n }
  have charged : ∃ n, countOpcode ctx op (state count) = .ok (state n) := by
    by_cases high : 96 < op.toNat
    · exact ⟨count + 1, by simp [countOpcode, ctx, SigVersion.isPreTapscript, state, high,
        show ¬ 201 < count + 1 by omega]⟩
    exact ⟨count, by simp [countOpcode, ctx, SigVersion.isPreTapscript, high]⟩
  obtain ⟨n, charge⟩ := charged
  change ∃ err, step ctx ⟨op, []⟩ nextByte (state count) = .error err
  simp only [step, dispatch, List.length_nil, show ¬ 520 < 0 by decide, ite_false,
    charge, bind, Except.bind]
  rcases bad with ⟨disabled, _⟩ | ⟨invalid, _⟩ | ⟨required, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨.disabledOpcode, by rw [disabled]; rfl⟩
  · rcases invalid.decode.2.2 with h | h <;> exact ⟨.badOpcode, by rw [h]; rfl⟩
  · refine ⟨.invalidStackOperation, ?_⟩
    simp only [stackUsers, List.mem_cons, List.not_mem_nil, or_false] at required
    repeat' first | rfl | (rcases required with rfl | required)
  · exact ⟨.opReturn, rfl⟩
  · exact ⟨.badOpcode, rfl⟩

end BtcLean.Impl.ISA.Spend
