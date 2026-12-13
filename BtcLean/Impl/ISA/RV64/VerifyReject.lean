import BtcLean.Impl.ISA.RV64.VerifyCopy

/-!
  # Rejecting the empty stack in RV64 VerifyScript

  Both evaluations returned true. The verifier now checks equality of
  the begin and end pointers before any read of the top stack element.
  Equality selects SCRIPT_ERR_EVAL_FALSE.

  Checked claims:
  * An empty main stack takes the failure branch.
  * A supplied error output receives code two.
  * Cleanup starts with three null pointers for the copied work stack.
  * Both destructor loops exit immediately. The return restores the ABI.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard : Word}

/-- The two empty work stacks select the failure path. Only a non-null
error pointer receives the four-byte eval-false code. -/
theorem reject (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (yes : regs 10 = 1) (headers : Stacks sp m)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩ (fun t =>
      t.pc = base + 374 ∧ t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 24 = guard ∧ t.regs 23 = 0 ∧ t.regs 22 = 0 ∧ t.regs 27 = 0 ∧
      t.mem = report m (r 15) 2) := by
  obtain ⟨top, gp, tp, err, _, _, _, _, canary⟩ := live
  obtain ⟨start, finish, _, begin', end', cap⟩ := headers
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, finish, start, ite_eq_left (by decide)]
  iterate 2 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [top, begin', end', cap, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, top, gp, tp, canary, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  exact ⟨status absent, _, .refl, rfl, top, gp, tp, canary, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1400000 in
-- Check the final canary test and reloads from the save area.
/-- The final guard check and register restores return the verdict
held in s5 to the original caller. -/
theorem retire {canary : Word} (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4)
    (ptr : regs 24 = guard) (saved : Saved m sp canary r)
    (valid : DataAccess p.readable guard 8) (value : readLE m guard 8 = canary)
    (ex : TextAccess p base part.size) :
    Returns p ⟨base + 472, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = regs 21 ∧ t.mem = m) := by
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, copy⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base part.size) := Need.some.mpr ex
  rv_block mapped
  rw [top, ptr, value]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), valid, ?_⟩
  erw [copy, BitVec.xor_self, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  iterate 13 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte,
    gp, tp, stack, true_and]
  have dest : readLE m (sp + 712) 8 &&& ~~~1 = r 1 := by
    erw [ra]
    exact link
  exact ⟨dest, ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩

/-- With two empty work vectors the cleanup code never calls delete.
The verifier checks its canary, restores the ABI and returns false. -/
theorem cleanup {canary : Word} (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4)
    (ptr : regs 24 = guard) (start : regs 23 = 0) (finish : regs 22 = 0)
    (headers : Stacks sp m) (saved : Saved m sp canary r)
    (valid : DataAccess p.readable guard 8) (value : readLE m guard 8 = canary)
    (ex : TextAccess p base part.size) :
    Returns p ⟨base + 374, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have skip : CheckedArrives p ⟨base + 374, regs, m⟩ (fun t =>
      t.pc = base + 472 ∧ t.mem = m ∧ t.regs 21 = 0 ∧
      t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.regs 24 = guard) := by
    rv_block mapped
    rw [finish, start, ite_eq_left (by decide)]
    rv_block mapped
    rw [start, ite_eq_left (by decide)]
    rv_block mapped
    rw [top, headers.1, headers.2.1, ite_eq_left (by decide)]
    iterate 2 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    rv_block mapped
    exact ⟨_, .refl, rfl, rfl, rfl, top, gp, tp, ptr⟩
  obtain ⟨⟨pc, rs, mem⟩, path, dest, same, no, here, global, thread, key⟩ := skip
  dsimp only at dest same no here global thread key
  subst pc mem
  apply Returns.prepend path
  rw [← no]
  exact retire mapped access aligned stack link here global thread key saved valid value ex

/-- False is returned at the caller's link with its registers intact.
An optional error output contains SCRIPT_ERR_EVAL_FALSE. -/
def Rejected (sp : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
  (r 15 ≠ 0 → (readLE t.mem (r 15) 4).truncate 32 = 2) ∧
  Preserved sp (r 15) m t.mem

/-- After the second successful empty evaluation the outer verifier
fails its stack test, reports the error and retires its own return. -/
theorem finish {s : State} {canary : Word} (mapped : Text.Mapped base part s.mem)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (back : Back base sp guard canary r m 328 s)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (separate : r 15 ≠ 0 → DisjointRead (r 15) 4 sp 720)
    (value : Constant p m sp (r 15) guard canary)
    (ex : TextAccess p base part.size) :
    Returns p s (Rejected sp r m) := by
  obtain ⟨pc, regs, heap⟩ := s
  obtain ⟨dest, yes, _, live, prior, headers, saved⟩ := back
  dsimp only at mapped dest yes live prior headers saved
  subst pc
  obtain ⟨⟨addr, rs, mem⟩, path, loc, top, gp, tp, ptr, start, last, _, same⟩ :=
    reject mapped access aligned live yes headers status ex
  dsimp only at loc top gp tp ptr start last same
  subst addr mem
  apply Returns.prepend path
  have image := path.mapped mapped ex.2
  have write : Preserved sp (r 15) m (report heap (r 15) 2) := by
    intro a n away
    by_cases h : r 15 = 0
    · rw [report, ite_eq_left h, prior _ _ away]
    · rw [report, ite_eq_right h, (away.2.2 h).read_store, prior _ _ away]
  have kept := saved.after (keeps_report heap 2 separate)
  have vectors := headers.after (heap := report heap (r 15) 2)
    (fun k lo hi => keeps_report heap 2 separate k lo (by omega))
  have guardRead := (write _ _ value.2.2).trans value.2.1
  obtain ⟨before, after, rest, ret, step, pc, restored, no, memory⟩ :=
    cleanup image access aligned stack link top gp tp ptr start last vectors kept
      value.1 guardRead ex
  refine ⟨before, after, rest, ret, step, pc, restored, no, ?_, ?_⟩
  · intro nz
    rw [memory, report, ite_eq_right nz, readLE_store32]
    rfl
  · rwa [memory]

end BtcLean.Impl.ISA.RV64.Verify
