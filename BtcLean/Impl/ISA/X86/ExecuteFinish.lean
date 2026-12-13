import BtcLean.Impl.ISA.X86.ExecuteDropped
import BtcLean.Impl.ISA.RV64.ExecutePostDrop

/-!
  # Completing the plain x86-64 locking script

  The continuation reloads the receiver without testing either
  DropN result. With no P2SH or witness program it advances the
  script index to two and returns done to the execution loop.

  Checked claims:
  * The continuation makes the same four engine updates as RV64.
  * Step returns done with a nil error for any two DropN result words.
  * The loop then calls CheckErrorCondition with the final flag set.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The continuation ignores the DropN result and updates the engine
for the completed second script. No third header is loaded. -/
theorem finishScript (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440) (read : UserSpan p.readable vm 440)
    (write : UserSpan p.writable vm 440)
    (top : r 4 = sp + 128) (saved : readLE m (sp + 384#64) 8 = vm)
    (plain : Plain m vm 1) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 453, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1667 ∧ t.regs 4 = sp + 128 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = completedStep m vm) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  obtain ⟨second, size, p2sh, legacy, _⟩ := plain
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot frame (by decide), ?_⟩
  x86_execute_store mapped safe write
  simp only [zeroAdd]
  x86_execute_store mapped safe write
  rename_i image written
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, second]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  x86_block image
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, p2sh]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  x86_block image
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, legacy]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  x86_block image
  x86_block image
  simp only [zeroAdd, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i next updated
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, Scan.read_eight, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block next
  simp only [zeroAdd]
  x86_execute_store mapped safe write
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, Scan.read_eight, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The linked Step epilogue returns done and nil to the loop. -/
theorem leaveStep (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 128)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31) :
    RunToRet (some p) ⟨btcdAMD64EngineStepBase + 1667, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 376) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The two DropN result registers are unrestricted. A plain second
script finishes Step with a nil error after the four engine writes. -/
theorem resumeStep (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (frame : UserSpan p.readable sp 440) (read : UserSpan p.readable vm 440)
    (write : UserSpan p.writable vm 440) (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 128) (receiver : readLE m (sp + 384) 8 = vm)
    (plain : Plain m vm 1)
    (saved : readLE m (sp + 368) 8 = sp + 400)
    (link : readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 31) :
    Returns p ⟨btcdAMD64EngineStepBase + 453, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteLoopBase + 31 ∧ t.regs 4 = sp + 384 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = completedStep m vm ∧ t.regs 0 = 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  obtain ⟨_, ⟨pc, a, fl, out, tls⟩, run, ready, stack, g, seg, l, h, same⟩ :=
    finishScript (f := f) (fs := fs) mapped ex safe frame read write top receiver plain
  dsimp only at ready stack g seg l h same
  subst pc out tls
  have kept := completedStep_framed m vm
  obtain ⟨before, t, path, decoded, last, addr, rsp, bp, g', seg', l', h', mem, result⟩ :=
    leaveStep (f := fl) (fs := fs) (kept.mapped safe mapped) ex frame stack
      ((kept _ _ (apart.flip.field 368 8 (by decide))).trans saved)
      ((kept _ _ (apart.flip.field 376 8 (by decide))).trans link)
  exact ⟨before, t, run.trans path, decoded, last, addr, rsp, bp, g'.trans g, seg',
    l'.trans l, h'.trans h, mem, result⟩

/-- The execution loop saves the address after CheckErrorCondition
in the slot previously used for the Step link. -/
def checkCall (m : Memory) (sp : Word) : Memory :=
  storeLE 8 m (sp + 376) (btcdAMD64ExecuteLoopBase + 56)

/-- With done set and no error the loop calls CheckErrorCondition
on the original engine with the final flag set. -/
theorem conditionCall (mapped : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (ex : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (read : UserSpan p.readable sp 440) (write : UserSpan p.writable sp 440)
    (top : r 4 = sp + 384) (saved : readLE m (sp + 416#64) 8 = vm)
    (done : r 0 = 1) (nil : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64ExecuteLoopBase + 31, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase ∧ t.regs 4 = sp + 376 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.regs 3 = 1 ∧ t.mem = checkCall m sp) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [done, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
