import BtcLean.Impl.ISA.X86.LoopStepCode

/-!
  # The code of btcd's executeLoop on x86-64

  The loop calls Step until it reports an error or the end of the last script.
  At the end it checks the result on the main stack. The frame has 16 bytes and
  the saved frame pointer.

  Checked claims:
  * Each block does what this module says, for every result of Step.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

namespace Rounds

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp g vm : Word}
  {s : State}

private theorem down : sp + 18446744073709551608#64 = sp - 8 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

/-- The loop opens its frame at `sp`, saves the engine and calls Step. -/
theorem opened (code : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (run : Runs btcdAMD64ExecuteLoopBase (sp + 24) g s) (write : UserSpan p.writable sp 40)
    (guard : UserSpan p.readable (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 24).toNat)
    (below : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64EngineStepBase (btcdAMD64ExecuteLoopBase + word 31) sp g
        (puts s.mem sp [(16, 8, s.regs 5), (32, 8, s.regs 0)]) t ∧ t.regs 0 = s.regs 0 := by
  have stack := run.stack
  have thread := run.thread
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack, thread]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (Execute.above room)]
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 16 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 32 8 (by decide)) fun code => ?_
  x86_block code
  x86_block code
  x86_norm [stack]
  rw [down]
  exact ⟨below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- Step did one opcode, and the loop calls it again. -/
theorem again (code : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 31) sp g s) (more : s.regs 0 = 0)
    (good : s.regs 3 = 0) (read : UserSpan p.readable sp 40)
    (back : readLE s.mem (sp + word 32) 8 = vm) (below : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64EngineStepBase (btcdAMD64ExecuteLoopBase + word 31) sp g s.mem t ∧
        t.regs 0 = vm := by
  have stack := run.stack
  have back' : readLE s.mem (sp + 32#64) 8 = vm := back
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [good]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [more]
  rw [ite_eq_left (by decide)]
  x86_block code
  x86_norm [stack, back']
  rw [down]
  exact ⟨read.field 32 8 (by decide), below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- Step returned an error, and the loop returns it. -/
theorem stops (code : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 31) sp g s) (bad : s.regs 3 ≠ 0)
    (read : UserSpan p.readable sp 40)
    (canonical : (readLE s.mem (sp + word 24) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 24) 8) (sp + word 32) g t ∧
      t.regs 0 = s.regs 3 ∧ t.mem = s.mem := by
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack]
  rw [ite_eq_left (by simpa using bad)]
  x86_block code
  x86_norm [stack]
  exact ⟨read.field 16 8 (by decide), read.field 24 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Step reported the end of the last script. The loop checks the result. -/
theorem checks (code : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 31) sp g s) (done : s.regs 0 = 1)
    (good : s.regs 3 = 0) (read : UserSpan p.readable sp 40)
    (back : readLE s.mem (sp + word 32) 8 = vm) (below : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64CheckErrorConditionBase (btcdAMD64ExecuteLoopBase + word 56) sp g s.mem t ∧
        t.regs 0 = vm ∧ t.regs 3 = 1 := by
  have stack := run.stack
  have back' : readLE s.mem (sp + 32#64) 8 = vm := back
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [good]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [done]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [stack, back']
  rw [down]
  exact ⟨read.field 32 8 (by decide), below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The loop returns the result of the check. -/
theorem leaves (code : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 56) sp g s) (read : UserSpan p.readable sp 40)
    (canonical : (readLE s.mem (sp + word 24) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 24) 8) (sp + word 32) g t ∧
      t.regs 0 = s.regs 0 ∧ t.mem = s.mem := by
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack]
  exact ⟨read.field 16 8 (by decide), read.field 24 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end Rounds

end BtcLean.Impl.ISA.X86.Loop
