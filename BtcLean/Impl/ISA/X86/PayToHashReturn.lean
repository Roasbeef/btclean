import BtcLean.Impl.ISA.X86.PayToHashOuter

/-!
  # Step, the loop and Execute return on x86-64

  Checked claims:
  * When all scripts have ended, the loop asks for the last check.
  * Its result is the result of Execute.
  * An error of the check between two scripts is the result of Execute, too.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm main bp ra : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- Step reports that it is done. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem (links sp vm bp ra) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 1667) sp g s) :
    CheckedArrives p s fun u => Runs (btcdAMD64ExecuteLoopBase + 31) (sp + word 256) g u ∧
      u.regs 0 = 1 ∧ u.regs 3 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 248#64) 8 = btcdAMD64ExecuteLoopBase + 31 := known% k 248 8
    (btcdAMD64ExecuteLoopBase + 31)
  go_step text run [back]
  exact ⟨k.get user 240 8 (by decide), k.get user 248 8 (by decide), by decide, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- The loop asks for the last check. -/
theorem ask (h : Kept p H outer sp g depth I start s.mem (saves sp vm bp ra) 0 s.mem)
    (code : Linked p I start (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (btcdAMD64ExecuteLoopBase + 31) sp g s) (r0 : s.regs 0 = 1) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64CheckErrorConditionBase (btcdAMD64ExecuteLoopBase + 56) sp g s.mem u ∧
      u.regs 0 = vm ∧ u.regs 3 = 1 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 32 8 (vm)]
  exact ⟨k.get user 32 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The loop returns the result of the check. -/
theorem unwind (h : Kept p H outer sp g depth I start first (saves sp vm bp ra) cost s.mem)
    (code : Linked p I start (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (user : Canonical p) (run : Runs (btcdAMD64ExecuteLoopBase + 56) sp g s) :
    CheckedArrives p s fun u => Runs (btcdAMD64ExecuteBase + 48) (sp + 32) g u ∧
      u.regs 0 = s.regs 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 24#64) 8 = btcdAMD64ExecuteBase + 48 := known% k 24 8
    (btcdAMD64ExecuteBase + 48)
  go_step text run [back]
  exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide), by decide, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- An error between two scripts is the result of the loop. -/
theorem abort (h : Kept p H outer sp g depth I start first (saves sp vm bp ra) cost s.mem)
    (code : Linked p I start (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (user : Canonical p) (run : Runs (btcdAMD64ExecuteLoopBase + 31) sp g s)
    (r3 : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u => Runs (btcdAMD64ExecuteBase + 48) (sp + 32) g u ∧
      u.regs 0 = s.regs 3 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 24#64) 8 = btcdAMD64ExecuteBase + 48 := known% k 24 8
    (btcdAMD64ExecuteBase + 48)
  go_step text run []
  rw [ite_eq_left (by simpa using r3)]
  go_step text run [back]
  exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide), by decide, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- Execute returns the result of the loop. -/
theorem quit (h : Kept p H outer sp g depth I start first (saves sp vm bp ra) cost s.mem)
    (code : Linked p I start (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (user : Canonical p) (canonical : ra.toNat < 2 ^ 47)
    (run : Runs (btcdAMD64ExecuteBase + 48) (sp + 32) g s) :
    CheckedArrives p s fun u => Runs ra (sp + word 56) g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 5 = bp ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have at_ (x : Word) : sp + 32 + x = sp + (32 + x) := BitVec.add_assoc _ _ _
  have back : readLE s.mem (sp + 32 + 16#64) 8 = ra := at_ 16 ▸ known% k 48 8 (ra)
  have link : readLE s.mem (sp + 32 + 8) 8 = bp := at_ 8 ▸ known% k 40 8 (bp)
  go_step text run [back, link]
  exact ⟨at_ 8 ▸ k.get user 40 8 (by decide), at_ 16 ▸ k.get user 48 8 (by decide), canonical,
    ⟨rfl, at_ 24, run.thread, run.low, run.high⟩, trivial⟩

/-- Step returns the error of the check between two scripts. -/
theorem refuse (h : Kept p H layout sp g depth I start first (links sp vm bp ra) cost s.mem)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 655) sp g s) (r0 : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => Runs (btcdAMD64ExecuteLoopBase + 31) (sp + word 256) g u ∧
      u.regs 3 = s.regs 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 248#64) 8 = btcdAMD64ExecuteLoopBase + 31 := known% k 248 8
    (btcdAMD64ExecuteLoopBase + 31)
  go_step text run []
  rw [ite_eq_left (by simpa using r0)]
  go_step text run [back]
  exact ⟨k.get user 240 8 (by decide), k.get user 248 8 (by decide), by decide, rfl, rfl,
    run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
