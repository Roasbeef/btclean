import BtcLean.Impl.ISA.RV64.LoopStepCode

/-!
  # The code of btcd's executeLoop on RV64

  The loop calls Step until it reports an error or the end of the last script.
  At the end it checks the result on the main stack.

  Checked claims:
  * Each block does what this module says, for every result of Step.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

namespace Rounds

set_option hygiene false in
/-- Decode a stretch of the loop. The numbers are its start and its length. -/
macro "round_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64ExecuteLoop $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len))

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f vm ra : Word}

/-- The loop opens its frame, saves the engine and calls Step. -/
theorem opened (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (stack : r 2 = f + 24) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + 24).toNat)
    (write : Span p.writable f 40) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + word 40 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (32, 8, r 10)] := by
  rw [show btcdRV64ExecuteLoopBase = btcdRV64ExecuteLoopBase + BitVec.ofNat 64 0 from rfl]
  round_piece 0 40
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- It calls Step again. -/
theorem calls (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (stack : r 2 = f) (read : Span p.readable f 40) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + word 32) 8 = vm) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 34, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + word 40 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m := by
  round_piece 34 6
  simp only [stack, show readLE m (f + 32) 8 = vm from saved]
  subst eq
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), _, .refl, rfl, rfl, stack,
    rfl, rfl, rfl⟩

/-- Step did one opcode, and the loop goes on. -/
theorem again (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (more : r 10 = 0) (good : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 40, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteLoopBase + word 34 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = m := by
  round_piece 40 12
  rw [good, ite_eq_right (by decide)]
  rv_block mapped 12
  rw [more, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Step returned an error, and the loop returns it. -/
theorem stops (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (stack : r 2 = f) (bad : r 11 ≠ 0) (area : DataAccess p.readable f 8)
    (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 40, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 24 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧
        t.mem = m := by
  round_piece 40 4
  rw [ite_eq_left (by rwa [bne_iff_ne])]
  subst eq
  change CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 68, _, m⟩ _
  round_piece 68 12
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

/-- Step reported the end of the last script. The loop checks the result. -/
theorem checks (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (done : r 10 = 1) (good : r 11 = 0) (stack : r 2 = f) (read : Span p.readable f 40)
    (align : f.toNat % 8 = 0) (saved : readLE m (f + word 32) 8 = vm) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 40, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + word 60 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧ t.mem = m := by
  round_piece 40 20
  rw [good, ite_eq_right (by decide)]
  rv_block mapped 20
  rw [done, ite_eq_right (by decide)]
  rv_block mapped 20
  simp only [stack, show readLE m (f + 32) 8 = vm from saved]
  subst eq
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), _, .refl, rfl, rfl, stack,
    rfl, rfl, rfl, rfl⟩

/-- The loop returns the result of the check. -/
theorem leaves (image : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (run : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (stack : r 2 = f) (area : DataAccess p.readable f 8) (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + word 60, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 24 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.mem = m := by
  round_piece 60 8
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

end Rounds

end BtcLean.Impl.ISA.RV64.Loop
