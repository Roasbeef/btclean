import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopErrors

/-!
  # The errors of verifyWitnessProgram on x86-64

  The function builds a script error in the frame, and the Go runtime converts
  it to an interface value.

  Checked claims:
  * Every check of a version-zero program that fails ends with an error that is
    not nil. The function then changes only its frame.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode Fills fail_fill)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64VerifyWitnessProgramBase

/-- Its frame and its argument slots. -/
abbrev layout : Layout := ⟨384, 32⟩

/-- From offset `off` the function returns the converted error. -/
def Ends (off : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p →
    link.toNat < 2 ^ 47 → Kept p H layout sp g depth I start first [(384, 8, link)] cost s.mem →
    Runs (here + word off) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word 392) g u ∧ u.regs 0 ≠ 0 ∧ u.mem = s.mem

/-- Decode the stores of an error block. -/
macro (name := startFill) "start_fill" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user deep h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine Kept.put user h linked 352 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run []
  refine Kept.put user h linked 360 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run []
  refine Kept.put user h linked 368 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    by change _ + _ = _; decide, rfl⟩))

/-- Decode the return of an error. -/
macro (name := startEnd) "start_end" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user canonical h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 384#64) 8 = link := h.holds (384, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [back]
  exact ⟨h.get user 376 8 (by decide), h.get user 384 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩))

/-- The error value for a witness of a key hash program without two items. -/
theorem count_fills : Fills here btcdAMD64VerifyWitnessProgram layout 482 541 352 := by
  start_fill

/-- Its return. -/
theorem count_ends : Ends 541 := by start_end

/-- The error value for a script that does not have the hash of the program. -/
theorem hash_fills : Fills here btcdAMD64VerifyWitnessProgram layout 753 812 352 := by
  start_fill

/-- Its return. -/
theorem hash_ends : Ends 812 := by start_end

/-- The error value for a script of more than 10000 bytes. -/
theorem long_fills : Fills here btcdAMD64VerifyWitnessProgram layout 1139 1198 352 := by
  start_fill

/-- Its return. -/
theorem long_ends : Ends 1198 := by start_end

/-- The error value for an empty witness. -/
theorem empty_fills : Fills here btcdAMD64VerifyWitnessProgram layout 1217 1276 352 := by
  start_fill

/-- Its return. -/
theorem empty_ends : Ends 1276 := by start_end

/-- The error value for a program of a wrong size. -/
theorem size_fills : Fills here btcdAMD64VerifyWitnessProgram layout 1295 1354 352 := by
  start_fill

/-- Its return. -/
theorem size_ends : Ends 1354 := by start_end

/-- The error value for an item of more than 520 bytes. -/
theorem item_fills : Fills here btcdAMD64VerifyWitnessProgram layout 2148 2207 352 := by
  start_fill

/-- Its return. -/
theorem item_ends : Ends 2207 := by start_end

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth d cost off next : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {post : State → Prop}

/-- A failed check returns an error. -/
theorem fails (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (e : ErrorCode p lib H d I start) (user : Canonical p)
    (fills : Fills here btcdAMD64VerifyWitnessProgram layout off next 352) (ends : Ends next)
    (canonical : (here + word next).toNat < 2 ^ 47) (back : link.toNat < 2 ^ 47)
    (deep : 8 + d ≤ depth)
    (k : Kept p H layout sp g depth I start first [(384, 8, link)] cost s.mem)
    (run : Runs (here + word off) sp g s) (room : cost + H.charge 24 ≤ H.room first)
    (done : ∀ t, Runs link (sp + word 392) g t → t.regs 0 ≠ 0 →
      Kept p H layout sp g depth I start first [(384, 8, link)] (cost + H.charge 24) t.mem →
      Served p lib post t) : Served p lib post s := by
  refine fail_fill e code user fills canonical deep ⟨by decide, by decide⟩ k run room
    fun t run k => ?_
  refine .block (ends code user back k run) fun u ⟨run, bad, same⟩ => ?_
  rw [← same] at k
  exact done u run bad k

end BtcLean.Impl.ISA.X86.WitnessStart
