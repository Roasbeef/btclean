import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.LoopJudgeCode
import BtcLean.Impl.ISA.Timelock

/-!
  # The code of Step for a witness program on RV64

  After the script that leaves a witness program Step counts this script, calls
  CheckErrorCondition and passes the witness of the input to verifyWitnessProgram.

  Checked claims:
  * The second script of a plain input and the third one of a P2SH input reach this
    case if the engine holds a witness program.
  * After each of the two calls Step returns an error, or it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Loop.Stepping

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f back vm table row wit : Word}
  {n i count len cap : Nat}

/-- The case for a witness program: the second script of an input that is not P2SH,
and the third one of a P2SH input. -/
def Programmed (index : Nat) (mark program : Word) : Prop :=
  ((index = 1 ∧ mark = 0) ∨ (index = 2 ∧ mark ≠ 0)) ∧ program ≠ 0

/-- Step selects the case for a witness program. -/
theorem program_case (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n)
    (kind : Programmed n (readLE m (vm + 82) 1) (readLE m (vm + 392) 8)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 302, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 710 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = word n ∧ t.regs 10 = vm ∧ t.mem = m := by
  obtain ⟨which, some⟩ := kind
  have small : n < 2 ^ 63 := by omega
  refine arrives (later image run self read lined index small (by omega))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, idx1, self1, one1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 idx1 self1 one1 mem1
  subst mem1
  rcases which with ⟨rfl, mark⟩ | ⟨rfl, mark⟩
  · rw [ite_eq_left rfl] at pc1
    subst pc1
    step_piece 386 24
    simp only [self1, mark]
    refine ⟨byte_slot read 82 (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_block mapped 24
    simp only [one1 rfl]
    rw [ite_eq_right (by decide)]
    rv_block mapped 24
    simp only [self1]
    refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_left (by simpa using some)]
    subst eq
    exact ⟨_, .refl, rfl, sp1, g1, idx1, self1, rfl⟩
  · rw [ite_eq_right (by decide)] at pc1
    subst pc1
    step_piece 686 24
    rw [idx1, ite_eq_right (by decide)]
    rv_block mapped 24
    simp only [self1]
    refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by simpa using some)]
    rv_block mapped 24
    simp only [self1]
    refine ⟨byte_slot read 82 (by decide), ?_⟩
    rw [ite_eq_right (by simpa using mark)]
    subst eq
    exact ⟨_, .refl, rfl, sp1, g1, idx1, self1, rfl⟩

/-- Step counts the script and calls CheckErrorCondition. -/
theorem program_checks (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (index : r 5 = word n) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 710, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 722 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = 0 ∧
        t.mem = storeLE 8 m (vm + 152) (word (n + 1)) := by
  step_piece 710 12
  simp only [self, index, store64]
  rw [show (word n + 1 : Word) = word (n + 1) from (BitVec.ofNat_add n 1).symm]
  refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
    fun mapped => ?_
  rv_block mapped 12
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, self, rfl, rfl⟩

/-- The script did not leave a true item. -/
theorem program_refused (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (bad : r 10 ≠ 0)
    (top : r 2 = f) (saved : readLE m f 8 = back) (link : DataAccess p.readable f 8) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 722, r, m⟩ (Declined f back r m) := by
  change CheckedArrives p ⟨btcdRV64EngineStepBase + 722, r, m⟩ _
  rv_window image run
  rw [ite_eq_left (by simpa using bad)]
  rv_window image run
  rw [top, saved]
  exact ⟨link, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- verifyWitnessProgram returned an error. -/
theorem program_fails (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (bad : r 10 ≠ 0)
    (top : r 2 = f) (saved : readLE m f 8 = back) (link : DataAccess p.readable f 8) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 768, r, m⟩ (Declined f back r m) := by
  change CheckedArrives p ⟨btcdRV64EngineStepBase + 768, r, m⟩ _
  rv_window image run
  rw [ite_eq_left (by simpa using bad)]
  rv_window image run
  rw [top, saved]
  exact ⟨link, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- verifyWitnessProgram returned nil, and Step goes on. -/
theorem program_passes (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (good : r 10 = 0)
    (frame : Span p.readable f 296) (aligned : f.toNat % 8 = 0) (top : r 2 = f)
    (saved : readLE m (f + 264) 8 = vm) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 768, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 814 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.mem = m := by
  step_piece 768 10
  rw [ite_eq_right (by simpa using good)]
  rv_block mapped 10
  simp only [top, saved]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

/-- Step passes the witness of the input to verifyWitnessProgram. -/
theorem program_asks (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) (good : r 10 = 0)
    (frame : Span p.readable f 296) (aligned : f.toNat % 8 = 0) (top : r 2 = f)
    (saved : readLE m (f + 264) 8 = vm) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) (inputs : (readLE m (vm + 24) 8).toNat = count)
    (index : readLE m (vm + 72) 8 = word i) (inside : i < count)
    (list : readLE m (vm + 16) 8 = table) (entry : DataAccess p.readable (table + word (8 * i)) 8)
    (at_ : readLE m (table + word (8 * i)) 8 = row) (record : Span p.readable row 96)
    (even : row.toNat % 8 = 0) (slice : SliceAt m (row + 64) wit (word len) (word cap)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 722, r, m⟩ fun t =>
      t.pc = btcdRV64VerifyWitnessProgramBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 768 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = wit ∧
        t.regs 12 = word len ∧ t.regs 13 = word cap ∧ t.mem = m := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have cell (o : Word) (fits : o.toNat + 8 ≤ 96) (even' : o.toNat % 8 = 0) :
      DataAccess p.readable (row + o) 8 := Spend.rvSlot record even fits (by decide) even'
  have := (readLE m (vm + 24) 8).isLt
  step_piece 722 46
  rw [ite_eq_right (by simpa using good)]
  rv_block mapped 46
  simp only [top, saved]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [index, ite_eq_right (by
    rw [decide_eq_true_eq, inputs, word, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped 46
  have place : (word i <<< 3 : Word) = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have field (o : Word) : row + 64 + o = row + (64 + o) := BitVec.add_assoc _ _ _
  obtain ⟨one, two, three⟩ := slice
  rw [field] at one two three
  simp only [list, place, at_]
  refine ⟨slot _ (by decide) (by decide), entry, cell _ (by decide) (by decide),
    cell _ (by decide) (by decide), cell _ (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, one, two, three, rfl⟩

end BtcLean.Impl.ISA.RV64.Loop.Stepping
