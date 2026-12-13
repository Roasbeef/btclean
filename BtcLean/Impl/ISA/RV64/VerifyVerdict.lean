import BtcLean.Impl.ISA.RV64.VerifyRelease

/-!
  # The final status in RV64 VerifyScript

  After testing the witness the verifier can accept or report
  SCRIPT_ERR_WITNESS_UNEXPECTED. Both paths release the temporary
  witness program, which is empty after a failed template check.

  Checked claims:
  * Acceptance clears the optional error and preserves the true result.
  * An unexpected witness writes code 42 and sets the verdict to false.
  * An unallocated witness program needs no delete before stack cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard verdict : Word}

/-- The verifier prefix through the witness program and P2SH calls. -/
def verdictCode := region coreRV64VerifyScript 0 1116

/-- The saved stack copy has no allocated elements. -/
def EmptyCopy (m : Memory) (sp : Word) : Prop :=
  readLE m (sp + 80) 8 = 0 ∧ readLE m (sp + 88) 8 = 0 ∧ readLE m (sp + 96) 8 = 0

/-- The two saved vector cursors are zero and the verdict is in s5. -/
def Ready (r : Nat → Word) (sp guard verdict : Word) (regs : Nat → Word) : Prop :=
  Leaving r sp guard verdict regs ∧ regs 23 = 0 ∧ regs 22 = 0

/-- With no backing buffer the local witness program needs no release.
The computed verdict survives the jump to the stack destructor. -/
theorem noProgram (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (ready : Ready r sp guard verdict regs) (null : readLE m (sp + 104) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 934, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ t.mem = m ∧ Ready r sp guard verdict t.regs) := by
  rv_block mapped
  rw [ready.1.1, null, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, ready⟩

/-- The two status paths retain exactly the caller's live registers,
the error address and the truth-test result. -/
def Reporting (r : Nat → Word) (sp guard : Word) (regs : Nat → Word) : Prop :=
  Leaving r sp guard 1 regs ∧ regs 8 = r 15

/-- Acceptance clears a supplied error and retains the true verdict. -/
theorem accept (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : EmptyCopy m sp)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 988, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 0 ∧ Ready r sp guard 1 t.regs) := by
  obtain ⟨⟨top, gp, tp, key, yes⟩, err⟩ := args
  obtain ⟨start, stop, last⟩ := copy
  rv_block mapped
  rw [top, start, stop, last, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, yes⟩, rfl, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  refine ⟨status absent, ?_⟩
  have now : Text.Mapped base verdictCode (storeLE 4 m (r 15) 0) := fun i hi =>
    ((status absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 0).trans (mapped i hi)
  rv_block now
  exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, yes⟩, rfl, rfl⟩

/-- An unexpected witness rejects the input with code 42. The failure
verdict is set even when the caller omits the error output. -/
theorem unexpected (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : EmptyCopy m sp)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 918, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 42 ∧ Ready r sp guard 0 t.regs) := by
  obtain ⟨⟨top, gp, tp, key, _⟩, err⟩ := args
  obtain ⟨start, stop, last⟩ := copy
  rv_block mapped
  rw [top, start, stop, last, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    rv_block mapped 934
    exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, rfl⟩, rfl, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  refine ⟨status absent, ?_⟩
  have now : Text.Mapped base verdictCode (storeLE 4 m (r 15) 42) := fun i hi =>
    ((status absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 42).trans (mapped i hi)
  rv_block now 934
  exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, rfl⟩, rfl, rfl⟩

/-- The verifier reaches the common stack destructor with its Boolean
verdict and the corresponding optional status update. -/
theorem publish {s : State} {ok : Bool} (mapped : Text.Mapped base verdictCode s.mem)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = if ok then base + 988 else base + 918)
    (args : Reporting r sp guard s.regs) (copy : EmptyCopy s.mem sp)
    (null : readLE s.mem (sp + 104) 8 = 0)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (separate : r 15 ≠ 0 → DisjointRead (r 15) 4 sp 720)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p s (fun t =>
      t.pc = base + 380 ∧ t.mem = report s.mem (r 15) (if ok then 0 else 42) ∧
      Ready r sp guard (if ok then 1 else 0) t.regs) := by
  have choose : CheckedArrives p s (fun t =>
      t.pc = base + 934 ∧ t.mem = report s.mem (r 15) (if ok then 0 else 42) ∧
      Ready r sp guard (if ok then 1 else 0) t.regs) := by
    obtain ⟨addr, rs, heap⟩ := s
    dsimp only at pc
    subst addr
    cases ok
    · exact unexpected mapped access aligned args copy status ex
    · exact accept mapped access aligned args copy status ex
  obtain ⟨⟨addr, rs, heap⟩, trace, dest, same, ready⟩ := choose
  dsimp only at dest same ready
  subst addr heap
  have image := trace.mapped mapped ex.2
  have empty := (keeps_report (lo := 0) s.mem (if ok then 0 else 42) separate
    104 (by decide) (by decide)).trans null
  obtain ⟨t, skip, post⟩ := noProgram image access aligned ready empty ex
  exact ⟨t, trace.trans skip, post⟩

end BtcLean.Impl.ISA.RV64.Verify
