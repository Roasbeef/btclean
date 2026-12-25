import BtcLean.Impl.ISA.LoopWitnessRule

/-!
  # The script that leaves a version-zero witness program

  Such a script is OP_0 and one direct push. This module does not depend on the
  architecture.

  Checked claims:
  * The run of the script leaves the program on top of an empty item, for each context.
  * The rule for a native program with an empty input script needs no other premise.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter (run)

variable {ctx : Context} {pk program : List UInt8} {stack : List (List UInt8)}

/-- The two opcodes of the script. -/
theorem program_shape (found : witnessProgram? pk = some (0, program)) :
    pk = 0 :: UInt8.ofNat program.length :: program ∧ 2 ≤ program.length ∧
      program.length ≤ 40 := by
  match pk with
  | [] | [_] => cases found
  | op :: size :: tail =>
    simp only [witnessProgram?] at found
    split at found
    · rename_i valid
      obtain ⟨low, high, which, eq⟩ := valid
      simp only [List.length_cons] at low high eq
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨zero, rfl⟩ := found
      have first : op = 0 := by
        rcases which with none | ⟨big, _⟩
        · exact none
        · by_contra some
          rw [ite_eq_right some] at zero
          omega
      subst first
      refine ⟨?_, by omega, by omega⟩
      have : UInt8.ofNat tail.length = size := by
        rw [← show size.toNat = tail.length by omega]
        exact UInt8.ofNat_toNat
      rw [this]
    · cases found

/-- The script leaves the program on top of an empty item. -/
theorem evalList_program (found : witnessProgram? pk = some (0, program))
    (few : stack.length < 999) : evalList ctx [pk] stack = .ok (program :: [] :: stack) := by
  obtain ⟨rfl, low, high⟩ := program_shape found
  have hpush := read_directPush (show program.length ≤ 75 by omega)
  have hsize : (UInt8.ofNat program.length).toNat = program.length := by simp; omega
  have hread : Token.read 0 (UInt8.ofNat program.length :: program) =
      some (⟨0, []⟩, UInt8.ofNat program.length :: program) := rfl
  rw [evalList, Interpreter.run_cons_of_read _ hread,
    Interpreter.step_push (by decide) (by decide) rfl (by simp [ExecState.initial]; omega)]
  dsimp only
  rw [Interpreter.run_cons_of_read _ hpush,
    Interpreter.step_push (by simp only; omega) (by simp only; omega) rfl
      (by simp [ExecState.initial]; omega)]
  simp [Interpreter.run_nil, ExecState.initial, evalList]

variable {flags : Flags} {spend : SpendContext} {witness : List (List UInt8)}

/-- The rule for an output with a version-zero program and an empty input script. -/
theorem native_rule (found : witnessProgram? pk = some (0, program))
    (active : flags.witness = true) (some : List UInt8) :
    verifyScript flags spend [] pk witness = .ok () ↔
      castToBool program = true ∧ ∃ script stack, Starts program witness script stack ∧
        Clean (evalList ⟨flags, .witnessV0, spend.signatureChecker none none, some⟩ [script]
          stack) :=
  native_iff found (evalList_program found (by decide)) active some

end BtcLean.Impl.ISA.Loop
