import BtcLean.Impl.ISA.X86.CoreTaprootRunPieces
import BtcLean.Impl.ISA.X86.WitnessProgramKeyCode

/-!
  # The call of ExecuteWitnessScript in the script path of x86-64
  # VerifyWitnessProgram

  Core starts the budget of the signature checks at the size of the witness
  plus 50, marks it as set and calls ExecuteWitnessScript for version 3. The
  callee gets the items without the script and the control block.

  Checked claims:
  * The arguments of the call are in place.
  * The return goes to the common exit of the function.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Witness (Linked programEntry executeEntry)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp checker flags count : Word} {r : Nat → Word}
  {f : Flags}

/-- ExecuteWitnessScript is called with the items below the script. -/
theorem tapCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (size : readLE m (sp + 32#64) 8 = count)
    (user : readLE m (sp + 40#64) 8 = checker) (word_ : readLE m (sp + 52#64) 4 = flags) :
    CheckedArrives p ⟨programEntry + 2651, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 7 = r 14 ∧ t.regs 6 = count - 2#64 ∧
      t.regs 2 = sp + 112#64 ∧ t.regs 1 = (flags.truncate 32).zeroExtend 64 ∧ t.regs 8 = 3 ∧
      t.regs 9 = checker ∧
      Changes (spots sp [(18446744073709551592#64, 24), (602#64, 1), (608#64, 8)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551592#64, 8, programEntry + 2718),
        (18446744073709551600#64, 8, sp + 528#64), (18446744073709551608#64, 8, r 13),
        (602#64, 1, 1), (608#64, 8, r 0 + 50#64)]) := by
  have ex := (runPiece linked .call).2
  replace linked := (runPiece linked .call).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2651 = RunPiece.call.base + 0 by decide]
  x86_steps 3 linked ex room [top, frame, size, user, word_]
  x86_steps 1 linked ex room [top, frame, size, user, word_]
  x86_steps 1 linked ex room [top]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply], ?_,
    by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply],
    by simp [put_apply], by simp [put_apply], by spot_changes, ?_⟩
  · simp [calleeSaved, put_apply]
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, trivial, trivial, by decide, trivial⟩

/-- The return goes on at the common exit. -/
theorem tapBack (linked : Linked p m) :
    CheckedArrives p ⟨programEntry + 2718, r, f, m, fs⟩ (fun t =>
      t = ⟨programEntry + 1003, r, f, m, fs⟩) := by
  have ex := (runPiece linked .call).2
  replace linked := (runPiece linked .call).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2718 = RunPiece.call.base + 67 by decide]
  x86_block linked
  refine ⟨by dsimp only; decide, _, .refl, ?_⟩
  dsimp only
  rw [show RunPiece.call.base + (67#64 + (5#64 + BitVec.ofInt 64 (-1720))) = programEntry + 1003 by
    decide]

end BtcLean.Impl.ISA.X86.CoreTaproot
