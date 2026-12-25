import BtcLean.Impl.ISA.Spend.WitnessVersions
import BtcLean.Impl.ISA.X86.InterpreterArithmetic
import BtcLean.Impl.ISA.X86.InterpreterRunnable

/-!
  # EvalScript on a witness program on x86-64

  VerifyScript first runs a witness program as an ordinary script. The first
  opcode pushes the version.

  Checked claims:
  * EvalScript runs every witness program like the reference, from every
    stack, with at most 46 requests for storage.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.ISA.Spend (ProgramOpcode SimpleOpcode witnessProgram_budgeted)
open BtcLean.Script (SpendContext)

variable {op : UInt8} {flags : Script.Flags} {ctx : SpendContext} {version : Nat}
  {code program : List UInt8} {stack : List (List UInt8)}

/-- The opcodes 0x51 to 0x60 push the numbers 1 to 16. -/
private theorem small_listed : ∀ i : Fin 16, UInt8.ofNat (0x51 + i.val) ∈ arithmeticOpcodes := by
  decide

/-- Each opcode of a witness program has the result of the reference. -/
private theorem programOpcodeRuns (listed : ProgramOpcode op) : EcdsaRuns 22 op := by
  rcases listed with push | ⟨above, below⟩
  · exact simpleRuns (.inl push)
  · have eq : UInt8.ofNat (0x51 + (op.toNat - 0x51)) = op := by
      rw [show 0x51 + (op.toNat - 0x51) = op.toNat by omega]
      exact UInt8.ofNat_toNat
    have listed := small_listed ⟨op.toNat - 0x51, by omega⟩
    rw [eq] at listed
    exact @OpcodeRuns.ecdsa 22 op (@OpcodeRuns.more 5 22 op (arithmeticRuns listed) (by decide))

/-- EvalScript runs a witness program like the reference. -/
theorem runnable_program {long : Prop}
    (shape : Script.witnessProgram? code = some (version, program)) :
    Runnable long .base flags ctx (23 * 2) code stack :=
  ⟨ProgramOpcode, fun _ => 22, fun _ => programOpcodeRuns, witnessProgram_budgeted shape 22,
    fun bad => absurd bad (Spend.eval_ne_invalidNumber rfl
      (fun _ => ProgramOpcode.not_readsNumber) (witnessProgram_budgeted shape 22))⟩

end BtcLean.Impl.ISA.X86.Interpreter
