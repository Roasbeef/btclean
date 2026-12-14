import BtcLean.Impl.ISA.RV64.ExecuteFinish

/-!
  # Continuing a nonterminal Step on RV64

  Step tests the tokenizer's signed cursor and length after advancing
  the opcode index. With unread bytes, it returns without switching
  scripts or consuming a stack item.

  Checked claims:
  * A nil tokenizer error and a smaller cursor take the early return.
  * Step restores the loop frame and returns false and a nil error.
  * The loop reloads its receiver and calls Step again.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- Step advances the opcode index and reaches the early return when
the signed tokenizer cursor is below the signed script length. -/
theorem moreBytes {ordinal : Word} (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 5 = vm) (idx : readLE m (vm + 160) 8 = ordinal)
    (nil : readLE m (vm + 248) 8 = 0)
    (more : signed32 (readLE m (vm + 204) 4) < signed32 (readLE m (vm + 184) 8)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 240, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1236 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (vm + 160) (ordinal + 1)) := by
  rv_block mapped
  simp only [ptr, idx, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, nil]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, decide_eq_true_eq,
    BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  unfold signed32 at more
  rw [ite_eq_left more]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Step returns false and a nil error, restoring the caller's
stack pointer and preserving the goroutine and memory. -/
theorem leaveMore {ra : Word} (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 1236, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The linked execution loop reloads its engine and calls Step
again after a false return with a nil error. -/
theorem again (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 256) (more : r 10 = 0) (nil : r 11 = 0)
    (saved : readLE m (sp + 288) 8 = vm) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + 40, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 40 ∧
      t.regs 2 = sp + 256 ∧ t.regs 10 = vm ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [more, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, saved, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
