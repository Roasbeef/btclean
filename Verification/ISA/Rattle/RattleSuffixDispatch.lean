import RattleSuffixRequest

/-!
  # The occupied stack branch after the failed interpreter return

  Stop instruction fetch at the first comparison in the destructor.
  The POPs discard the outgoing argument slots. A zero in AL selects
  the failure branch and loads the occupied end and array address.

  Checked claims:
  * Seven cycles run from VerifyScript+324 to VerifyScript+750.
  * These cycles form a prefix of the caller's checked cleanup trace.
-/

namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Verify

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp first last : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {s t u : State}

private def piece := isa_region part 0 750
private def code := piece.val
private theorem code_eq : code = region part 0 750 := piece.property

private def dispatchState (base sp fs first last : Word) (r : Nat → Word) (m : Memory) : State :=
  let a := put (put r 4 (sp + 1864)) 8 (readLE m (sp + 1856) 8)
  let b := put (put (put a 12 0) 4 (sp + 1872)) 9 (readLE m (sp + 1864) 8)
  ⟨base + 750, put (put b 3 last) 13 first, .logic false 0, m, fs⟩

private theorem branch (mapped : Mapped base code m)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (no : r 0 = 0)
    (start : readLE m (sp + 1984#64) 8 = first)
    (stop : readLE m (sp + 1992#64) 8 = last)
    (ex : UserSpan p.executable base code.size) (target : (base + 750).toNat < 2 ^ 47) :
    Segment p ⟨base + 324, r, f, m, fs⟩ (fun k t =>
      k = 7 ∧ t = dispatchState base sp fs first last r m) := by
  rattle_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [no, ite_eq_left (by decide)]
  rattle_block mapped 750
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [stop, start]
  exact Segment.stop target ⟨rfl, rfl⟩

private theorem continuation {site : Word} (path : CheckedTrace (callee p site) s t)
    (run : CheckedTrace p s u) (pc : u.pc = site) : CheckedTrace p t u := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact run
  | head step _ ih =>
    rcases run.cases_head with rfl | ⟨_, other, tail⟩
    · obtain ⟨_, _, _, pos, ex, _⟩ := step
      exact ((ex.2 0 pos).2.2 (by simpa using pc)).elim
    cases Option.some.inj ((until_step step).step_eq.symm.trans other.step_eq)
    exact ih tail

/-- Every checked cleanup trace reaching the main stack comparison
starts with the seven processor cycles for the failure branch. The
first arrival retains both occupied bounds, the thread and all memory. -/
theorem dispatch (mapped : Mapped base part s.mem)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (top : s.regs 4 = sp + 1856) (bp : s.regs 5 = sp + 2624) (no : s.regs 0 = 0)
    (start : readLE s.mem (sp + 1984#64) 8 = first)
    (stop : readLE s.mem (sp + 1992#64) 8 = last)
    (ex : UserSpan p.executable base part.size)
    (pc : s.pc = base + 324) (trace : CheckedTrace p s u) (target : u.pc = base + 750) :
    ∃ t, CheckedTrace p s t ∧ Runs true { s with flags := .unknown } t 7 ∧
      t.pc = base + 750 ∧ t.fsBase = s.fsBase ∧ Leaving sp first last false t.regs ∧
      t.mem = s.mem ∧ CheckedTrace p t u := by
  have bytes := region_mapped mapped 0 750
  have small := region_span ex (show 0 + 750 ≤ part.size by decide +kernel)
  rw [BitVec.add_zero, ← code_eq] at bytes small
  have text : UserSpan (callee p (base + 750)).executable base code.size := by
    apply callee_span small
    intro i hi hit
    change i < 750 at hi
    have eq := congrArg BitVec.toNat (add_left_cancel hit)
    simp at eq
    omega
  have valid : (base + 750).toNat < 2 ^ 47 := (ex.2 750 (by decide +kernel)).1
  obtain ⟨_, _, _, path, _, rfl, rfl⟩ :=
    branch (p := callee p (base + 750)) (f := s.flags) (fs := s.fsBase)
      bytes access aligned top bp no start stop text valid
  obtain ⟨_, _, _, _, run, rfl, rfl⟩ :=
    branch (p := p) (f := .unknown) (fs := s.fsBase)
      bytes access aligned top bp no start stop small valid
  have entry : (⟨base + 324, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by rw [← pc]
  rw [entry] at path
  refine ⟨_, until_trace path, ?_, rfl, rfl, ⟨rfl, bp, rfl, rfl, rfl⟩, rfl,
    continuation path trace target⟩
  intro d bias initial q ram cpu page input
  obtain ⟨memory, ctl, quiet, addr, gprs, flags, thread⟩ := input
  change q.rip = s.pc at addr
  rw [pc] at addr
  apply (run cpu page ⟨memory, ctl, quiet, addr, gprs, flags, by intro bad; contradiction⟩).mono
  intro out r result
  obtain ⟨heap, preserved, ordinary, rip, regs, same, _⟩ := result
  refine ⟨heap, preserved, ordinary, rip, regs, same, ?_⟩
  intro _
  rw [preserved.fs, ← ctl.fs]
  exact thread rfl

#assert_axioms dispatch

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
