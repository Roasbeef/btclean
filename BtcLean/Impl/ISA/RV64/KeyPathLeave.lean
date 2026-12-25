import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.ExecuteCheckEntry
import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.ScriptHashThird

/-!
  # The end of a Taproot key spend in btcd's loop on RV64

  Checked claims:
  * After an error of verifyWitnessProgram, Step returns it to the loop, and
    the loop returns it.
  * After a nil error Step returns done and nil, because there is no other
    script.
  * The last check accepts a spend that has the Taproot mark, whatever is on
    the stack.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (conditionEntry leaveStep)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm o back : Word}

/-- Step forwards an error of verifyWitnessProgram. -/
theorem stepReject (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (fail : r 10 ≠ 0) (top : r 2 = sp) (saved : readLE m sp 8 = back)
    (even : back &&& ~~~1 = back) (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 768, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ite_eq_left (by simpa using fail)]
  rv_block mapped
  rw [top, saved]
  simpa [link] using even

/-- The loop forwards an error of Step. -/
theorem loopReject (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (fail : r 11 ≠ 0) (top : r 2 = sp) (saved : readLE m sp 8 = back)
    (even : back &&& ~~~1 = back) (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteLoopBase + 40, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ite_eq_left (by simpa using fail)]
  rv_block mapped
  rw [top, saved]
  simpa [link] using even

/-- There is no script after the witness program, so Step is done. -/
theorem stepDone (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (engine : r 5 = vm) (index : readLE m (vm + 152) 8 = 2) (size : readLE m (vm + 136) 8 = 2) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 814, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 1168 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (vm + 168) 0 := by
  rv_window mapped ex
  rw [engine, index, size]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [engine]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 0 (safe.storeField 168 8 (by decide))
  have two : readLE (storeLE 8 m (vm + 168) 0) (vm + 152) 8 = 2 := by
    simp (disch := decide) only [DisjointRead.read_field]
    exact index
  have count : readLE (storeLE 8 m (vm + 168) 0) (vm + 136) 8 = 2 := by
    simp (disch := decide) only [DisjointRead.read_field]
    exact size
  rv_window image ex
  simp only [BitVec.ofNat_eq_ofNat] at two count
  simp only [engine, BitVec.ofNat_eq_ofNat, two, count]
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), _, .refl, rfl, rfl, rfl, rfl⟩

/-- The last check of a marked spend. -/
theorem markedCheck
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (frame : Span p.readable sp 48) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (object : Span p.readable o 72) (some_ : o ≠ 0)
    (top : r 2 = sp) (engine : r 10 = vm) (held : readLE m (vm + 424) 8 = o)
    (marked : readLE m (o + 64) 1 = 1) (saved : readLE m sp 8 = back)
    (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64CheckErrorConditionBase + 36, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.regs 10 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [engine, held]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_block mapped
  rw [marked]
  refine ⟨⟨Nat.mod_one _, object.field 64 1 (by decide)⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [top, saved]
  have link : DataAccess p.readable sp 8 := ⟨aligned, by simpa using frame.field 0 8 (by decide)⟩
  simpa [link] using even

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
