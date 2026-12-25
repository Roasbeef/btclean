import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.Spend.AnswerVerdict

/-!
  # How a version-zero witness program starts

  btcd first makes all checks on the program and the witness and then runs one
  script under the rules of SegWit. This module states the checks and the final
  verdict in terms of the loop. It does not depend on the architecture.

  Checked claims:
  * The rule for a version-zero program accepts if and only if the checks pass
    and the script leaves exactly one item, which is true.
  * An input that spends a version-zero program is accepted if and only if the
    program is true as a stack item and this rule accepts.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter (run)

/-- The script of a version-zero program and its stack, with the top first. There
is none if the program or the witness has a wrong size, or if the program is not
the hash of the last item of the witness. -/
def opens (program : List UInt8) (witness : List (List UInt8)) :
    Option (List UInt8 × List (List UInt8)) :=
  if program.length = 32 then
    match witness.getLast? with
    | none => none
    | some script =>
      if Sha256.sha256 script = program then some (script, witness.dropLast.reverse) else none
  else if program.length = 20 then
    if witness.length = 2 then some (payToWitnessKeyHashScript program, witness.reverse) else none
  else none

/-- btcd runs the script of the program: it is not too long, it parses, and no
item of the stack is too long. -/
def Starts (program : List UInt8) (witness : List (List UInt8)) (script : List UInt8)
    (stack : List (List UInt8)) : Prop :=
  opens program witness = some (script, stack) ∧ script.length ≤ 10000 ∧ Spend.Parses script ∧
    ∀ x ∈ stack, x.length ≤ 520

/-- A program starts at most one script. -/
theorem Starts.unique {program : List UInt8} {witness : List (List UInt8)}
    {script script' : List UInt8} {stack stack' : List (List UInt8)}
    (one : Starts program witness script stack) (two : Starts program witness script' stack') :
    script' = script ∧ stack' = stack := by
  have := one.1.symm.trans two.1
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- The scripts ran, and they left exactly one item, which is true. -/
def Clean : Except ScriptError (List (List UInt8)) → Prop
  | .ok stack => TopTrue true stack
  | .error _ => False

variable {flags : Flags} {ctx : SpendContext} {program pk script : List UInt8}
  {witness stack : List (List UInt8)}

/-- The run of a witness script, as a run of the loop. -/
theorem executes_iff (some : List UInt8) :
    executeWitnessScript flags .witnessV0 (ctx.signatureChecker none none) 0 script stack = .ok () ↔
      (script.length ≤ 10000 ∧ Spend.Parses script ∧ ∀ x ∈ stack, x.length ≤ 520) ∧
        Clean (evalList ⟨flags, .witnessV0, ctx.signatureChecker none none, some⟩ [script]
          stack) := by
  unfold executeWitnessScript
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
  by_cases small : ∀ x ∈ stack, x.length ≤ 520
  swap
  · rw [ite_eq_left (by simpa using small)]
    exact ⟨nofun, fun h => absurd h.1.2.2 small⟩
  rw [ite_eq_right (by simpa using small)]
  by_cases size : script.length ≤ 10000
  swap
  · have fails : eval flags .witnessV0 (ctx.signatureChecker none none) 0 script stack =
        .error .scriptSize := by
      unfold eval evalState
      rw [ite_eq_left (show (SigVersion.witnessV0.isPreTapscript && _) = true from
        Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (by omega)⟩)]
      rfl
    rw [fails]
    exact ⟨nofun, fun h => absurd h.1.1 size⟩
  have same : eval flags .witnessV0 (ctx.signatureChecker none none) 0 script stack =
      (run ⟨flags, .witnessV0, ctx.signatureChecker none none, script⟩ script
        (.initial stack 0)).map (·.stack) := by
    unfold eval evalState
    rw [ite_eq_right fun h => absurd size (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).not_ge]
  rw [same, evalList]
  cases result : run ⟨flags, .witnessV0, ctx.signatureChecker none none, script⟩ script
      (.initial stack 0) with
  | error e => exact ⟨nofun, fun h => h.2.elim⟩
  | ok st =>
    have parses := Spend.parses_of_run result
    dsimp only [Except.map, evalList, Clean]
    rcases st.stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact ⟨nofun, fun h => h.2.elim⟩
    · dsimp only [TopTrue]
      cases castToBool x
      · simp
      · simpa [size, parses] using small
    · exact ⟨nofun, fun h => by cases h.2.2 rfl⟩

/-- The rule for a version-zero program accepts exactly if the checks pass and the
script leaves one true item. -/
theorem program_iff (some : List UInt8) (nested : Bool) :
    verifyWitnessProgram flags ctx witness 0 program nested = .ok () ↔
      ∃ script stack, Starts program witness script stack ∧
        Clean (evalList ⟨flags, .witnessV0, ctx.signatureChecker none none, some⟩ [script]
          stack) := by
  have finish {script : List UInt8} {stack : List (List UInt8)}
      (eq : opens program witness = Option.some (script, stack)) :
      executeWitnessScript flags .witnessV0 (ctx.signatureChecker none none) 0 script stack =
        .ok () ↔ ∃ script stack, Starts program witness script stack ∧
          Clean (evalList ⟨flags, .witnessV0, ctx.signatureChecker none none, some⟩ [script]
            stack) := by
    rw [executes_iff some]
    refine ⟨fun h => ⟨_, _, ⟨eq, h.1⟩, h.2⟩, fun ⟨script', stack', starts, clean⟩ => ?_⟩
    have := eq.symm.trans starts.1
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨starts.2, clean⟩
  have stops {e : SpendError} (eq : opens program witness = Option.none) :
      (Except.error e : Except SpendError Unit) = .ok () ↔
        ∃ script stack, Starts program witness script stack ∧
          Clean (evalList ⟨flags, .witnessV0, ctx.signatureChecker none none, some⟩ [script]
            stack) :=
    ⟨nofun, fun ⟨_, _, starts, _⟩ => absurd (eq.symm.trans starts.1) nofun⟩
  unfold verifyWitnessProgram
  rw [ite_eq_left rfl]
  by_cases wide : program.length = 32
  · rw [ite_eq_left wide]
    cases last : witness.getLast? with
    | none => exact stops (by unfold opens; rw [ite_eq_left wide, last])
    | some script =>
      dsimp only
      by_cases hash : Sha256.sha256 script = program
      · rw [ite_eq_left hash]
        exact finish (by unfold opens; rw [ite_eq_left wide, last]; exact ite_eq_left hash)
      · rw [ite_eq_right hash]
        exact stops (by unfold opens; rw [ite_eq_left wide, last]; exact ite_eq_right hash)
  rw [ite_eq_right wide]
  by_cases short : program.length = 20
  swap
  · rw [ite_eq_right short]
    exact stops (by unfold opens; rw [ite_eq_right wide, ite_eq_right short])
  rw [ite_eq_left short]
  by_cases two : witness.length = 2
  · rw [ite_eq_left two]
    exact finish (by unfold opens; rw [ite_eq_right wide, ite_eq_left short, ite_eq_left two])
  · rw [ite_eq_right two]
    exact stops (by unfold opens; rw [ite_eq_right wide, ite_eq_left short, ite_eq_right two])

/-- An input without an unlocking script that spends a version-zero program. The
output script leaves the program on the top of the stack. -/
theorem native_iff (native : witnessProgram? pk = some (0, program))
    (left : evalList ⟨flags, .base, ctx.signatureChecker none none, pk⟩ [pk] [] =
      .ok (program :: stack)) (active : flags.witness = true) (some : List UInt8) :
    verifyScript flags ctx [] pk witness = .ok () ↔
      castToBool program = true ∧ ∃ script stack, Starts program witness script stack ∧
        Clean (evalList ⟨flags, .witnessV0, ctx.signatureChecker none none, some⟩ [script]
          stack) := by
  have size : pk.length ≤ 10000 := (Spend.witnessProgram_shape native).1.trans (by decide)
  rw [evalList_eval size] at left
  rw [Spend.verifyScript_nativeProgram native left, ite_eq_left active]
  cases castToBool program
  · simp
  · rw [ite_eq_left rfl, program_iff some]
    simp

end BtcLean.Impl.ISA.Loop
