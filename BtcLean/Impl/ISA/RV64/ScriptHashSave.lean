import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # Step saves the stack of a P2SH unlocking script on RV64

  After the unlocking script Step tests the P2SH marker of the engine. If it is
  set, Step advances the script index, calls getStack and stores the returned
  slice in the engine.

  Checked claims:
  * Step calls getStack on the main stack with the script index at one.
  * After the return the engine holds the saved slice, and Step goes on to
    select the next script.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (resetCounters ignoreDrop)
open BtcLean.Impl.ISA.RV64.SavedStack (follow)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm q n cap : Word}

/-- Step resets its counters and advances the script index to one. -/
def saving (m : Memory) (vm : Word) : Memory := storeLE 8 (resetCounters m vm) (vm + 152) 1

/-- Step stores the saved slice in the engine. -/
def saveSlice (m : Memory) (vm q n cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (vm + 272) n) (vm + 280) cap) (vm + 264) q

/-- With the P2SH marker set, Step calls getStack after the unlocking script. -/
theorem saveCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (first : readLE m (vm + 152) 8 = 0) (marked : readLE m (vm + 82) 1 = 1) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = btcdRV64EngineStepBase + 332 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = saving m vm := by
  refine follow (ignoreDrop mapped ex safe frame aligned write align top saved) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp1, g1, arg, mem⟩
  dsimp only at at_ sp1 g1 arg mem
  subst pc m1
  have i1 : Mapped btcdRV64EngineStepBase btcdRV64EngineStep (resetCounters m vm) :=
    (mapped.afterStore 8 0 (safe.storeField 376 8 (by decide))).afterStore 8 0
      (safe.storeField 160 8 (by decide))
  have index : readLE (resetCounters m vm) (vm + 152) 8 = 0 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact first
  have marker : readLE (resetCounters m vm) (vm + 82) 1 = 1 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact marked
  rv_window i1 ex
  rw [arg, index]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window i1 ex
  rw [arg, marker]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window i1 ex
  simp only [arg, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i2 := i1.afterStore 8 1 (safe.storeField 152 8 (by decide))
  rv_window i2 ex
  exact ⟨_, .refl, rfl, rfl, sp1, g1, congrArg (· + 288) arg, rfl⟩

/-- When getStack returns, Step stores its result. The write barrier is off. -/
theorem saveReturn (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead (vm + 264) 24 btcdRV64Barrier 4)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (slice : r 10 = q ∧ r 11 = n ∧ r 12 = cap) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 332, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 814 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
      t.mem = saveSlice m vm q n cap := by
  obtain ⟨a10, a11, a12⟩ := slice
  rv_window mapped ex
  simp only [top, saved, a11, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i1 := mapped.afterStore 8 n (safe.storeField 272 8 (by decide))
  rv_window i1 ex
  simp only [a12, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i2 := i1.afterStore 8 cap (safe.storeField 280 8 (by decide))
  have quiet : readLE (storeLE 8 (storeLE 8 m (vm + 272) n) (vm + 280) cap) btcdRV64Barrier 4 =
      0 := by
    have one := away.storeField 16 8 (by decide)
    have two := away.storeField 8 8 (by decide)
    rw [BitVec.add_assoc] at one two
    exact (one.read_store _ _).trans ((two.read_store _ _).trans off)
  simp only [BitVec.ofNat_eq_ofNat] at quiet
  rv_window i2 ex
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨if decide (BitVec.zeroExtend 64
    (readLE _ btcdRV64Barrier 4) = 0) = true then _ else _, _, _⟩ _
  rw [quiet, ite_eq_left (by decide)]
  rv_window i2 ex
  simp only [a10, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i3 := i2.afterStore 8 q (safe.storeField 264 8 (by decide))
  rv_window i3 ex
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
