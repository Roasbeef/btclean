import BtcLean.Impl.ISA.RV64.CoreProgramCallCode
import BtcLean.Impl.ISA.RV64.CoreTapscriptCopyCode

/-!
  # RV64 VerifyWitnessProgram calls ExecuteWitnessScript for a tapscript

  Checked claims:
  * The call gets the items below the script, signature version 3 and the
    execution data with the budget.
  * After the return the function goes on at the exit that all runs share.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word} {vec src : Word}
  {n : Nat}

/-- The two fields of the execution data that the budget needs. -/
def budgetSlots : List (Word × Nat) := [(626#64, 1), (632#64, 8)]

/-- ExecuteWitnessScript is called with the items below the script. -/
theorem tapCall (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.running vec src (n + 2)) r)
    (checker : readLE m (C.sp + 8#64) 8 = C.checker) :
    CheckedArrives p ⟨programEntry + 1774, r, m⟩ fun t =>
      ExecuteArgs C src n (programEntry + 1812) 3 t ∧
      Regs (C.running vec src (n + 2)) t.regs ∧ Changes (spots C.sp budgetSlots) m t.mem ∧
      readLE t.mem (C.sp + 626#64) 1 = 1 ∧ readLE t.mem (C.sp + 632#64) 8 = r 15 + 50#64 := by
  obtain ⟨r2, r8, r18, r22, r19, -⟩ := runningRegs hold
  have less : word (n + 2) + 18446744073709551614#64 = word n := by
    rw [← X86.Counts.add n 2, BitVec.add_assoc]
    exact BitVec.add_zero _
  refine enterPiece .leaf 232 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r8, r18, r19, r22, checker, less]
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    keepRegs hold (by simp [ProgramCall.running, ProgramCall.live, put_apply]), by rv_spots, ?_, ?_⟩
  · exact X86.StackReads.one ..
  · rv_norm [and_self]

/-- The call returns to a jump. -/
theorem tapBack (linked : Linked p m) :
    CheckedArrives p ⟨programEntry + 1812, r, m⟩ fun t =>
      t.pc = programEntry + 838 ∧ t.regs = r ∧ t.mem = m := by
  refine enterPiece .leaf 270 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
