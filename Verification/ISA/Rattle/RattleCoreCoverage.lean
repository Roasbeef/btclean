import RattleCoreRegister
import RattleMemoryCore

/-!
  # Instruction coverage of Core finality

  The image contains a call to the stack-protector failure routine.
  Check its signed displacement, then require a proof that no fetched
  instruction through the first return can take that call.

  Checked claims:
  * Each reachable instruction has a dispatch proof for both dialects.
  * The complete sweep has 34 dispatch rules and one direct call.
  * Omitting the call obligation leaves a failed check.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages

/-- Rules that discharge an actual processor dispatch, including Core's guard loads. -/
def coreDispatch (op : Instruction) (i : Instr) : Bool :=
  covered op i || coreMemoryOK op i || coreRegOK op i

/-- The only alternative to a dispatch rule is a direct call with the
same signed displacement in both models. -/
def directCall (op : Instruction) : Instr → Bool
  | .branch (.call .b64 d) => decide (op = .call d.toInt)
  | _ => false

/-- Each row either dispatches or has a separate no-call proof obligation. -/
def coreRules (op : Instruction) (i : Instr) : Bool := coreDispatch op i || directCall op i

/-- Every instruction on a call-free prefix has a valid dispatch proof. -/
theorem core_rules : SoundRules true coreRules := by
  intro p s t r cpu op n i check noCall same flags pc quiet base allow aligned exec target
  simp only [coreRules, coreDispatch, Bool.or_eq_true] at check
  rcases check with (((h | h) | h) | h)
  · exact covered_sound h same flags pc quiet allow aligned exec target
  · obtain ⟨fs, user⟩ := base rfl
    exact (coreMemoryOK_sound h same flags pc quiet.flat fs user allow aligned exec).1.handles
  · exact coreRegOK_sound h same flags pc quiet exec
  unfold directCall at h
  split at h
  · exact (noCall _ (of_decide_eq_true h)).elim
  contradiction

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000

/-- The two dialects agree on the coverage requirement for every Core interval. -/
theorem core_covered : allCovered coreRules coreAMD64 = true := by decide +kernel

/-- Only the failure call at offset 119 lacks dispatch coverage.
All other instructions have rules in both decoder configurations. -/
theorem core_only_call :
    (sweep coreAMD64 0 coreAMD64.size).map (fun rows =>
      (rows.length, (rows.filter fun (a, b, op) =>
        !(covers coreDispatch coreAMD64 intel a b op &&
          covers coreDispatch coreAMD64 amd a b op)))) =
      some (35, [(119, 124, .call (-4275724))]) := by decide +kernel

#assert_axioms core_rules
#assert_axioms core_covered
#assert_axioms core_only_call

end BtcLean.Impl.ISA.X86.Rattle
