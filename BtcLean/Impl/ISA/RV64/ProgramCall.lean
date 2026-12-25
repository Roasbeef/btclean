import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.ScriptHashRedeem

/-!
  # Step checks a native witness program on RV64

  At the end of a locking script that is a witness program, Step checks the
  result of the script. Then it gives the witness of the input to
  verifyWitnessProgram.

  Checked claims:
  * Without the P2SH marker and with a witness program, Step calls
    CheckErrorCondition after the locking script.
  * After a nil error Step passes the witness to verifyWitnessProgram.
  * After a nil reply Step goes on to select the next script.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (resetCounters ignoreDrop)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (checking)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm rows input wit len cap count : Word} {n : Nat}

/-- With a witness program, Step checks the result of the locking script. -/
theorem checkCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (second : readLE m (vm + 152) 8 = 1) (unmarked : readLE m (vm + 82) 1 = 0)
    (program : readLE m (vm + 392) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64EngineStepBase + 722 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = 0 ∧
      t.mem = checking m vm := by
  refine follow (ignoreDrop mapped ex safe frame aligned write align top saved) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp1, g1, arg, mem⟩
  dsimp only at at_ sp1 g1 arg mem
  subst pc m1
  have i1 : Mapped btcdRV64EngineStepBase btcdRV64EngineStep (resetCounters m vm) :=
    (mapped.afterStore 8 0 (safe.storeField 376 8 (by decide))).afterStore 8 0
      (safe.storeField 160 8 (by decide))
  have index : readLE (resetCounters m vm) (vm + 152) 8 = 1 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact second
  have marker : readLE (resetCounters m vm) (vm + 82) 1 = 0 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact unmarked
  have held : readLE (resetCounters m vm) (vm + 392) 8 ≠ 0 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact program
  rv_window i1 ex
  rw [arg, index]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window i1 ex
  rv_window i1 ex
  rw [arg, marker]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window i1 ex
  rv_window i1 ex
  rw [arg]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using held)]
  rv_window i1 ex
  simp only [arg, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have i2 := i1.afterStore 8 2 (safe.storeField 152 8 (by decide))
  rv_window i2 ex
  exact ⟨_, .refl, rfl, rfl, sp1, g1, arg, rfl, rfl⟩

/-- After a nil error Step passes the witness of the input. -/
theorem witnessCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (list : readLE m (vm + 16) 8 = rows ∧ readLE m (vm + 24) 8 = count)
    (chosen : readLE m (vm + 72) 8 = word n) (bound : (word n).toNat < count.toNat)
    (row : DataAccess p.readable (rows + word (8 * n)) 8)
    (at_ : readLE m (rows + word (8 * n)) 8 = input)
    (fields : Span p.readable input 88) (inputAligned : input.toNat % 8 = 0)
    (witness : SliceAt m (input + 64) wit len cap) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 722, r, m⟩ fun t =>
      t.pc = btcdRV64VerifyWitnessProgramBase ∧ t.regs 1 = btcdRV64EngineStepBase + 768 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = wit ∧ t.regs 12 = len ∧
      t.regs 13 = cap ∧ t.mem = m := by
  obtain ⟨w0, w1, w2⟩ := witness
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at w0 w1 w2
  rv_window mapped ex
  rw [nil, ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [BitVec.ofNat_eq_ofNat] at saved list chosen w0 w1 w2
  simp only [top, BitVec.ofNat_eq_ofNat, saved, list, chosen]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr bound)]
  rv_window mapped ex
  have scale : word n <<< 3 = word (8 * n) := by
    rw [word, word, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 n = k
    bv_decide
  simp only [BitVec.ofNat_eq_ofNat, list, scale, at_, w0, w1, w2]
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), row,
    Spend.rvSlot fields inputAligned (by decide) (by decide) (by decide),
    Spend.rvSlot fields inputAligned (by decide) (by decide) (by decide),
    Spend.rvSlot fields inputAligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After a nil reply, Step selects the next script. -/
theorem programDone (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 768, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 814 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
      t.mem = m := by
  rv_window mapped ex
  rw [nil, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, saved]
  exact ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), _, .refl, rfl, top, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
