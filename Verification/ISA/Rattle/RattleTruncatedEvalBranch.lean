import RattleTruncatedStoreStep
import RattleTruncatedEvalExit

/-!
  # The x86-64 failed GetOp continuation in Core EvalScript

  From the reader call site the failed test selects the error handler.
  After reporting status, the two null alternate-stack bounds and
  the null data buffer bypass every deallocation.

  Checked claims:
  * The failed test, handler and cleanup reach the guard in eighteen
    cycles, with exactly the four-byte error write in memory.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.Truncated (writeError writeError_read)

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp ret err : Word} {m : Memory}
  {regs r : Nat → Word} {f : Flags}

private theorem failed_test (mapped : Mapped base Eval.body m)
    (ex : UserSpan p.executable base Eval.body.size) (no : regs 0 = 0)
    (target : (base + 2137).toNat < 2 ^ 47) :
    Segment p ⟨base + 533, regs, f, m, fs⟩ (fun k t =>
      k = 3 ∧ t = ⟨base + 2137, put regs 13 0, .logic false 0, m, fs⟩) := by
  rattle_block mapped
  rw [no, ite_eq_left (by decide)]
  exact Segment.stop target ⟨rfl, rfl⟩

private theorem report (mapped : Mapped base badOpcodeCode m)
    (ex : UserSpan p.executable base badOpcodeCode.size)
    (access : UserSpan p.readable sp 1848) (aligned : sp.toNat % 8 = 0)
    (bp : regs 5 = sp + 1840)
    (slot : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : UserSpan p.writable err 4) (nz : err ≠ 0) (word : err.toNat % 4 = 0)
    (valid : (base + -793).toNat < 2 ^ 47) :
    Segment p ⟨base + 0, regs, f, m, fs⟩ (fun k t =>
      k = 8 ∧ t.pc = base + -793 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = writeError m err) := by
  rattle_block mapped
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [slot, alt, last, ite_eq_right (by simpa using nz)]
  refine Segment.thenRun (badOpcode_step mapped ex rfl out word) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have current := Eval.mapStore (v := 15) mapped ex out
  rattle_block current
  refine Segment.stop valid ⟨rfl, rfl, rfl, bp, rfl, rfl, rfl, ?_⟩
  simp only [writeError, nz, ↓reduceIte]

private theorem cleanup (mapped : Mapped base Eval.body m)
    (access : UserSpan p.readable sp 1848) (aligned : sp.toNat % 8 = 0)
    (bp : regs 5 = sp + 1840) (cur : regs 13 = 0) (last : regs 15 = 0)
    (answer : regs 14 = 0) (vec : readLE m (sp + 288#64) 8 = 0)
    (ex : UserSpan p.executable base Eval.body.size) :
    Segment p ⟨base + 1344, regs, f, m, fs⟩ (fun k t =>
      k = 7 ∧ t.pc = base + 1438 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧
      t.regs 14 = 0 ∧ t.mem = m) := by
  rattle_block mapped
  rw [cur, last, ite_eq_left (by decide)]
  rattle_block mapped
  rw [last, ite_eq_left (by decide)]
  rattle_block mapped
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [vec, ite_eq_left (by decide)]
  exact Segment.stop (ex.2 1438 (by decide +kernel)).1 ⟨rfl, rfl, rfl, bp, answer, rfl⟩

private theorem thread_run {s t : State} {k : Nat} (run : Runs false s t k)
    (fs : t.fsBase = s.fsBase) : Runs true s t k := by
  intro d bias initial q ram cpu page input
  obtain ⟨bytes, ctl, quiet, pc, gprs, flags, thread⟩ := input
  apply (run cpu page ⟨bytes, ctl, quiet, pc, gprs, flags, by intro bad; contradiction⟩).mono
  intro out r result
  obtain ⟨memory, preserved, ordinary, rip, regs, same, _⟩ := result
  refine ⟨memory, preserved, ordinary, rip, regs, same, ?_⟩
  intro _
  rw [preserved.fs, ← ctl.fs, fs]
  exact thread rfl

/-- After a failed first GetOp, the machine reports error 15 and
reaches its guard in eighteen cycles. All starting arithmetic flags
lead to the same checked state at the guard load. -/
theorem truncated_eval_branch (frame : Eval.ExitFrame p m base sp fs ret err r)
    (aligned : sp.toNat % 8 = 0) (nz : err ≠ 0) (word : err.toNat % 4 = 0)
    (bp : regs 5 = sp + 1840) (no : regs 0 = 0) :
    ∃ guard, CheckedTrace p ⟨base + 533, regs, f, m, fs⟩ guard ∧
      Runs true ⟨base + 533, regs, .unknown, m, fs⟩ guard 18 ∧
      guard.pc = base + 1438 ∧ guard.fsBase = fs ∧ guard.regs 5 = sp + 1840 ∧
      guard.regs 14 = 0 ∧ guard.mem = writeError m err := by
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have tail := region_mapped frame.image 2137 44
  have fetch := region_span frame.exec
    (show 2137 + 44 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← badOpcodeCode_eq] at tail fetch
  have offset : base + 2137#64 + -793 = base + 1344 := by rw [BitVec.add_assoc]; rfl
  have target := (frame.exec.2 2137 (by decide +kernel)).1
  obtain ⟨_, _, _, start, _, rfl, rfl⟩ :=
    failed_test (f := f) (fs := fs) code ex no target
  obtain ⟨_, _, _, _, first, rfl, rfl⟩ :=
    failed_test (f := .unknown) (fs := fs) code ex no target
  have fp : put regs 13 0 5 = sp + 1840 := bp
  obtain ⟨_, _, ⟨pc, xs, g, heap, seg⟩, path, middle, rfl, dest, thread, rbp,
      cur, last, result, same⟩ :=
    report (fs := fs) (f := .logic false 0) tail fetch frame.access aligned fp
      frame.slot frame.alt frame.last (frame.out nz).1 nz word
      (by rw [offset]; exact (ex.2 1344 (by decide +kernel)).1)
  dsimp only at dest thread rbp cur last result same
  rw [offset] at dest
  rw [VectorFrame.addZero] at path middle
  subst pc seg heap
  have vec : readLE (writeError m err) (sp + 288#64) 8 = 0 :=
    (writeError_read (fun h => (frame.out h).2.field 288 8 (by decide))).trans frame.empty
  obtain ⟨_, _, guard, finish, final, rfl, done⟩ :=
    cleanup (f := g) (fs := fs) (Eval.preserve path code ex) frame.access aligned
      rbp cur last result vec ex
  have trace := (start.trans path).trans finish
  exact ⟨guard, trace, thread_run (Runs.append first (Runs.append middle final)) done.2.1, done⟩

#assert_axioms truncated_eval_branch

end BtcLean.Impl.ISA.X86.Rattle
