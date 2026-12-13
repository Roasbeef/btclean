import BtcLean.Impl.ISA.RV64.ExecuteDropped

/-!
  # Completing a plain locking script in Step

  The continuation ignores the two DropN result words. With no
  P2SH or witness program the script index advances to two. Step
  then clears the code separator and returns done.

  Checked claims:
  * Step resets both counters independently of the DropN result.
  * The linked script dispatch skips P2SH and witness processing
    when the corresponding engine fields are zero.
  * The two-script case returns done with a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm ra : Word}

/-- The operation-count and opcode-index resets after the drop. -/
def resetCounters (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 376) 0) (vm + 160) 0

/-- Step reloads its saved receiver and resets the two counters
regardless of the error returned by DropN. -/
theorem ignoreDrop (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 302 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.mem = resetCounters m vm) := by
  rv_block mapped
  simp only [top, saved, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 0 (safe.storeField 376 8 (by decide))
  rv_block image
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

/-- A plain script at index one skips the P2SH and witness paths. -/
theorem plainScript (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (second : readLE m (vm + 152) 8 = 1)
    (plain : readLE m (vm + 82) 1 = 0) (legacy : readLE m (vm + 392) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 302, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 806 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 1 ∧ t.regs 10 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, second]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  rw [ptr, plain]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  rw [ptr, legacy]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl⟩

/-- The script index advances to two and the last code separator
position resets to zero. -/
def finishedScript (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 152) 2) (vm + 168) 0

/-- The two linked length comparisons see the updated index equal
to the script count. No third header is loaded. -/
theorem finishScript (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (ptr : r 10 = vm)
    (second : r 5 = 1) (size : readLE m (vm + 136) 8 = 2) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 806, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1168 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = finishedScript m vm) := by
  simp only [BitVec.ofNat_eq_ofNat] at size
  rv_block mapped
  simp only [ptr, second, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 2 (safe.storeField 152 8 (by decide))
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, BitVec.ofNat_eq_ofNat,
    Scan.read_eight, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block image
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := image.afterStore 8 0 (safe.storeField 168 8 (by decide))
  rv_block last
  simp (disch := decide) only [DisjointRead.read_field, BitVec.ofNat_eq_ofNat,
    Scan.read_eight, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Step returns done and nil to the loop, restoring the goroutine
register and moving the stack pointer back to the loop frame. -/
theorem leaveStep (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 1168, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The reset and script transition touch only the four engine fields. -/
def completedStep (m : Memory) (vm : Word) : Memory :=
  finishedScript (resetCounters m vm) vm

/-- All the stores following the drop remain in the engine. -/
theorem completedStep_framed (m : Memory) (vm : Word) :
    Framed m (completedStep m vm) vm 440 := by
  unfold completedStep finishedScript resetCounters
  exact Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))))

/-- Both counters, the last code separator and the new script
index have the values for a completed second script. -/
theorem completedStep_fields (m : Memory) (vm : Word) :
    let out := completedStep m vm
    readLE out (vm + 376) 8 = 0 ∧ readLE out (vm + 160) 8 = 0 ∧
    readLE out (vm + 168) 8 = 0 ∧ readLE out (vm + 152) 8 = 2 := by
  simp (disch := decide) only [completedStep, finishedScript, resetCounters,
    DisjointRead.read_field, Scan.read_eight]
  trivial

/-- From the instruction after DropN, a plain second script returns
done and a nil error to the execution loop. The two words returned by
DropN need no restriction. -/
theorem resumeStep (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (apart : DisjointRead sp 296 vm 440)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (second : readLE m (vm + 152) 8 = 1) (size : readLE m (vm + 136) 8 = 2)
    (plain : readLE m (vm + 82) 1 = 0) (legacy : readLE m (vm + 392) 8 = 0)
    (link : readLE m sp 8 = btcdRV64ExecuteLoopBase + 40) :
    Returns p ⟨btcdRV64EngineStepBase + 292, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = sp + 256 ∧
      t.regs 27 = r 27 ∧ t.mem = completedStep m vm ∧
      t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  obtain ⟨⟨pc, a, out⟩, resets, ready, stack, g, ptr, same⟩ :=
    ignoreDrop mapped ex safe frame aligned write align top saved
  dsimp only at ready stack g ptr same
  subst pc out
  have image := resets.mapped mapped ex.2
  have keep (off : Word) (n : Nat)
      (one : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
      (two : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat) :
      readLE (resetCounters m vm) (vm + off) n = readLE m (vm + off) n :=
    ((DisjointRead.atOffsets vm one).read_store _ _).trans
      ((DisjointRead.atOffsets vm two).read_store _ _)
  obtain ⟨⟨pc, b, out⟩, checks, done, rsp, tg, idx, receiver, mem⟩ := plainScript image ex
    read align ptr ((keep _ _ (by decide) (by decide)).trans second)
    ((keep _ _ (by decide) (by decide)).trans plain)
    ((keep _ _ (by decide) (by decide)).trans legacy)
  dsimp only at done rsp tg idx receiver mem
  subst pc out
  obtain ⟨⟨pc, c, out⟩, advance, exitPC, sp', g', same⟩ :=
    finishScript image ex safe read write align receiver idx
      ((keep _ _ (by decide) (by decide)).trans size)
  dsimp only at exitPC sp' g' same
  subst pc out
  have access : DataAccess p.readable sp 8 :=
    ⟨aligned, by simpa using frame.field 0 8 (by decide)⟩
  have savedLink : readLE (completedStep m vm) sp 8 = btcdRV64ExecuteLoopBase + 40 :=
    (completedStep_framed _ _ _ _ (by simpa using apart.flip.field 0 8 (by decide))).trans link
  obtain ⟨before, t, path, decoded, last, pc, top', thread, endMem, result⟩ :=
    leaveStep (advance.mapped image ex.2) ex (sp'.trans (rsp.trans stack)) savedLink
      (by decide) access
  exact ⟨before, t, resets.trans (checks.trans (advance.trans path)), decoded, last, pc, top',
    thread.trans (g'.trans (tg.trans g)), endMem, result⟩

end BtcLean.Impl.ISA.RV64.Execute
