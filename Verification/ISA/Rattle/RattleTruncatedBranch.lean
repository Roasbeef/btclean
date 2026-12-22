import RattleReleaseRequest
import BtcLean.Impl.ISA.X86.VerifyTruncatedPublic

/-!
  # Rattle follows the failed unlocking return in x86-64 VerifyScript

  The two POPs discard the outgoing call slots. A zero in AL selects
  the failed path and the two null stack words skip both delete calls.
  The load of the stack guard is the next instruction.

  Checked claims:
  * The twelve cycles from +324 to +836 need no service transition.
  * Both tested processor configurations reach the same checked state
    for every incoming arithmetic flag setting and preserve FS and RAM.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Verify

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp : Word} {m : Memory}
  {r : Nat → Word} {f : Flags}

private def guardState (base sp fs : Word) (r : Nat → Word) (m : Memory) : State :=
  let first := put (put r 4 (sp + 1864)) 8 (readLE m (sp + 1856) 8)
  let second := put (put (put first 12 0) 4 (sp + 1872)) 9 (readLE m (sp + 1864) 8)
  ⟨base + 836, put (put (put second 3 0) 13 0) 14 0, .logic true 0, m, fs⟩

private theorem rejected_segment (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (no : r 0 = 0)
    (start : readLE m (sp + 1984#64) 8 = 0) (stop : readLE m (sp + 1992#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    Segment p ⟨base + 324, r, f, m, fs⟩ (fun k t => k = 12 ∧ t = guardState base sp fs r m) := by
  rattle_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [no, ite_eq_left (by decide)]
  rattle_block mapped
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [stop, start, ite_eq_left (by decide)]
  rattle_block mapped
  exact Segment.stop (ex.2 836 (by decide +kernel)).1 ⟨rfl, rfl⟩

/-- On failure with two null stack bounds, both processors and the
linked trace agree at the start of the guard check. The input flags
are arbitrary because the AL test overwrites them before the branch. -/
theorem truncated_branch (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (no : r 0 = 0)
    (start : readLE m (sp + 1984#64) 8 = 0) (stop : readLE m (sp + 1992#64) 8 = 0)
    (ex : UserSpan p.executable base part.size) :
    ∃ back, CheckedTrace p ⟨base + 324, r, f, m, fs⟩ back ∧
      Runs true ⟨base + 324, r, .unknown, m, fs⟩ back 12 ∧
      back.pc = base + 836 ∧ back.fsBase = fs ∧ back.regs 5 = sp + 2624 ∧
      back.regs 12 = 0 ∧ back.mem = m := by
  obtain ⟨_, _, _, path, _, rfl, rfl⟩ :=
    rejected_segment (fs := fs) (f := f) mapped access aligned top bp no start stop ex
  obtain ⟨_, _, _, _, run, rfl, rfl⟩ :=
    rejected_segment (fs := fs) (f := .unknown) mapped access aligned top bp no start stop ex
  refine ⟨_, path, ?_, rfl, rfl, bp, rfl, rfl⟩
  intro d bias initial q ram cpu page input
  obtain ⟨bytes, ctl, quiet, pc, gprs, flags, thread⟩ := input
  apply (run cpu page ⟨bytes, ctl, quiet, pc, gprs, flags, by intro bad; contradiction⟩).mono
  intro out r result
  obtain ⟨memory, preserved, ordinary, rip, regs, same, _⟩ := result
  refine ⟨memory, preserved, ordinary, rip, regs, same, ?_⟩
  intro _
  rw [preserved.fs, ← ctl.fs]
  exact thread rfl

#assert_axioms truncated_branch

end BtcLean.Impl.ISA.X86.Rattle
