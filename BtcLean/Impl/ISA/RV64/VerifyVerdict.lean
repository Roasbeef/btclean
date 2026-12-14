import BtcLean.Impl.ISA.RV64.VerifyRelease

/-!
  # The final status in RV64 VerifyScript

  After testing the witness the verifier can accept or report
  SCRIPT_ERR_WITNESS_UNEXPECTED. Both paths release the temporary
  witness program, which is empty after a failed template check.

  Checked claims:
  * Acceptance clears the optional error and preserves the true result.
  * An unexpected witness writes code 42 and sets the verdict to false.
  * A saved one-element vector reaches cleanup with byte size 24.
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

/-- Loading the optional stack preserves both vector cursors and
the capacity pointer until the destructor computes the size. -/
def Cursors (r : Nat → Word) (sp guard verdict first last limit : Word)
    (regs : Nat → Word) : Prop :=
  Leaving r sp guard verdict regs ∧ regs 23 = first ∧ regs 22 = last ∧ regs 27 = limit

variable {first last limit : Word}

/-- With no witness program the verifier computes the saved
vector's byte capacity before entering the stack destructor. -/
theorem noProgramWithCopy (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (ready : Cursors r sp guard verdict first last limit regs)
    (null : readLE m (sp + 104) 8 = 0) (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 934, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ t.mem = m ∧
        Cursors r sp guard verdict first last (limit - first) t.regs) := by
  rv_block mapped
  rw [ready.1.1, null, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, ready.1, ready.2.1, ready.2.2.1, ?_⟩
  rw [ready.2.2.2, ready.2.1]
  rfl

/-- With no backing buffer the local witness program needs no release.
The computed verdict survives the jump to the stack destructor. -/
theorem noProgram (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (ready : Ready r sp guard verdict regs) (null : readLE m (sp + 104) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 934, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ t.mem = m ∧ Ready r sp guard verdict t.regs) := by
  obtain ⟨t, path, dest, same, live, left, right, _⟩ :=
    noProgramWithCopy mapped access aligned ⟨ready.1, ready.2.1, ready.2.2, rfl⟩ null ex
  exact ⟨t, path, dest, same, live, left, right⟩

/-- The two status paths retain exactly the caller's live registers,
the error address and the truth-test result. -/
def Reporting (r : Nat → Word) (sp guard : Word) (regs : Nat → Word) : Prop :=
  Leaving r sp guard 1 regs ∧ regs 8 = r 15

/-- Acceptance clears a supplied error and retains the saved cursors. -/
theorem acceptWithCopy (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : readLE m (sp + 80) 8 = first ∧
      readLE m (sp + 88) 8 = last ∧ readLE m (sp + 96) 8 = limit)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 988, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 0 ∧
        Cursors r sp guard 1 first last limit t.regs) := by
  obtain ⟨⟨top, gp, tp, key, yes⟩, err⟩ := args
  obtain ⟨start, stop, endPtr⟩ := copy
  rv_block mapped
  rw [top, start, stop, endPtr, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, yes⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  refine ⟨status absent, ?_⟩
  have now : Text.Mapped base verdictCode (storeLE 4 m (r 15) 0) := fun i hi =>
    ((status absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 0).trans (mapped i hi)
  rv_block now
  exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, yes⟩, rfl, rfl, rfl⟩

/-- Acceptance clears a supplied error and retains the true verdict. -/
theorem accept (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : EmptyCopy m sp)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 988, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 0 ∧ Ready r sp guard 1 t.regs) := by
  obtain ⟨t, path, dest, same, live, left, right, _⟩ :=
    acceptWithCopy mapped access aligned args copy status ex
  exact ⟨t, path, dest, same, live, left, right⟩

/-- An unexpected witness selects the false verdict, preserves the
saved cursors and writes code 42 if requested. -/
theorem unexpectedWithCopy (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : readLE m (sp + 80) 8 = first ∧
      readLE m (sp + 88) 8 = last ∧ readLE m (sp + 96) 8 = limit)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 918, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 42 ∧
        Cursors r sp guard 0 first last limit t.regs) := by
  obtain ⟨⟨top, gp, tp, key, _⟩, err⟩ := args
  obtain ⟨start, stop, endPtr⟩ := copy
  rv_block mapped
  rw [top, start, stop, endPtr, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    rv_block mapped 934
    exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, rfl⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  refine ⟨status absent, ?_⟩
  have now : Text.Mapped base verdictCode (storeLE 4 m (r 15) 42) := fun i hi =>
    ((status absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 42).trans (mapped i hi)
  rv_block now 934
  exact ⟨_, .refl, rfl, rfl, ⟨top, gp, tp, key, rfl⟩, rfl, rfl, rfl⟩

/-- An unexpected witness rejects the input with code 42. The failure
verdict is set even when the caller omits the error output. -/
theorem unexpected (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (copy : EmptyCopy m sp)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 918, regs, m⟩ (fun t =>
      t.pc = base + 934 ∧ t.mem = report m (r 15) 42 ∧ Ready r sp guard 0 t.regs) := by
  obtain ⟨t, path, dest, same, live, left, right, _⟩ :=
    unexpectedWithCopy mapped access aligned args copy status ex
  exact ⟨t, path, dest, same, live, left, right⟩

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

/-- The verifier reports the result and reaches the destructor with
a single saved vector element and a 24-byte allocation. -/
theorem publishSaved {dst : Word} {s : State} {ok : Bool}
    (mapped : Text.Mapped base verdictCode s.mem)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = if ok then base + 988 else base + 918)
    (args : Reporting r sp guard s.regs)
    (copy : Core.Output.Header s.mem (sp + 80) dst (dst + 24) (dst + 24))
    (null : readLE s.mem (sp + 104) 8 = 0)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (separate : r 15 ≠ 0 → DisjointRead (r 15) 4 sp 720)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p s (fun t =>
      t.pc = base + 380 ∧ t.mem = report s.mem (r 15) (if ok then 0 else 42) ∧
      Cursors r sp guard (if ok then 1 else 0) dst (dst + 24) 24 t.regs) := by
  have choose : CheckedArrives p s (fun t =>
      t.pc = base + 934 ∧ t.mem = report s.mem (r 15) (if ok then 0 else 42) ∧
      Cursors r sp guard (if ok then 1 else 0) dst (dst + 24) (dst + 24) t.regs) := by
    obtain ⟨addr, rs, heap⟩ := s
    dsimp only at pc
    subst addr
    simp only [Core.Output.Header, BitVec.add_assoc] at copy
    cases ok
    · exact unexpectedWithCopy mapped access aligned args copy status ex
    · exact acceptWithCopy mapped access aligned args copy status ex
  obtain ⟨⟨addr, rs, heap⟩, trace, dest, same, ready⟩ := choose
  dsimp only at dest same ready
  subst addr heap
  have image := trace.mapped mapped ex.2
  have empty := (keeps_report (lo := 0) s.mem (if ok then 0 else 42) separate
    104 (by decide) (by decide)).trans null
  obtain ⟨t, skip, post⟩ := noProgramWithCopy image access aligned ready empty ex
  have size : dst + 24 - dst = 24 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [size] at post
  exact ⟨t, trace.trans skip, post⟩

end BtcLean.Impl.ISA.RV64.Verify
