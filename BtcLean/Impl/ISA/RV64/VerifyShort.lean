import BtcLean.Impl.ISA.RV64.VerifyRoute
import BtcLean.Impl.ISA.RV64.VerifyDecision

/-!
  # Finishing a successful truth test in RV64 VerifyScript

  The true stack branch alone does not imply acceptance. The linked
  template calls and witness check determine the verdict. The release
  contracts cover only reached sized deletes of the two allocations.

  Checked claims:
  * The linked template calls preserve the inputs of the destructors.
  * The caller receives the computed verdict and the corresponding
    status with all saved registers restored.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r regs : Nat → Word} {s t : State}
  {base sp low guard canary fresh buf cap witness : Word}
  {enabled empty p2sh : Bool} {live : Word → Prop} {response : State → Option State}

/-- The optional stack copy stays empty throughout the two tests. -/
theorem EmptyCopy.routed (copy : EmptyCopy m sp) (change : Routed sp low m heap) :
    EmptyCopy heap sp := by
  have keep := change.1
  unfold Keeps at keep
  simpa (disch := decide) only [EmptyCopy, keep] using copy

/-- The stack header and its allocated element stay intact while the
template checks borrow only their own frames and temporary slots. -/
theorem OneItem.routed (one : OneItem p m sp fresh buf cap)
    (change : Routed sp low m heap)
    (safe : DisjointRead sp 128 fresh 24) (away : DisjointRead low 120 fresh 24) :
    OneItem p heap sp fresh buf cap := by
  obtain ⟨stack, nz, read, align, value, limit⟩ := one
  refine ⟨?_, nz, read, align, ?_, ?_⟩
  · have keep := change.1
    unfold Keeps at keep
    simpa (disch := decide) only [Single, keep] using stack
  · exact (change.2.2.1 fresh 8 (by simpa using safe.field 0 8 (by decide))
      (by simpa using away.field 0 8 (by decide))).trans value
  · exact (change.2.2.1 _ _ (safe.field 16 8 (by decide))
      (away.field 16 8 (by decide))).trans limit

/-- The verifier and delete symbol remain loaded through the checked
branch, and the guard still matches the caller's saved copy. -/
theorem Cleanup.routed (env : Cleanup p live base sp guard canary r s.mem)
    (path : CheckedTrace p s t) (change : Routed sp low s.mem t.mem)
    (safe : DisjointRead sp 128 guard 8) (away : DisjointRead low 120 guard 8) :
    Cleanup p live base sp guard canary r t.mem :=
  ⟨⟨path.mapped env.code.1 env.code.2.1.2, env.code.2⟩,
    ⟨path.mapped env.release.1 env.release.2.1.2, env.release.2⟩,
    env.frame, env.aligned, env.caller, env.saved.after change.2.1,
    env.key.1, env.key.2.1, (change.2.2.1 _ _ safe away).trans env.key.2.2⟩

/-- A true stack item from a short legacy program yields the caller's
final Boolean and status. The witness rule can still turn success into
rejection. Only the owned payload and vector may require external calls. -/
theorem finishShort (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (safe : ClearSafe base sp witness r enabled)
    (truth : TopChoice base sp guard r regs m true s) (ptr : regs 18 = witness)
    (flag : r 13 &&& 2048 = if enabled then 2048 else 0)
    (bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0)
    (flags : enabled → p2sh) (off : r 13 &&& 256 = 0)
    (cleanup : Cleanup p live base sp guard canary r s.mem)
    (key : DisjointRead sp 128 guard 8)
    (one : OneItem p s.mem sp fresh buf cap) (copy : EmptyCopy s.mem sp)
    (item : DisjointRead sp 128 fresh 24) (apart : DisjointRead low 120 fresh 24)
    (slot : StatusSlot p live sp guard fresh (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s (fun out =>
      ∃ heap, Routed sp low m heap ∧ Decided r live heap (!(enabled && !empty)) out) := by
  have eq := truth.2.1
  subst m
  obtain ⟨t, path, frame, decision⟩ := routeShort env safe truth ptr flag bit flags off
  have next := cleanup.routed path frame key env.key.2
  have stack := one.routed frame item apart
  have text := env.code.executed path
  obtain ⟨start, mid, back, run, dest, first, second, before, out, tail, ret, step, result⟩ :=
    returnDecision next text.1 text.2.1 decision (copy.routed frame) frame.2.2.2 stack slot
      (fun entry prefixRun => runtime entry (path.trans prefixRun))
  exact ⟨start, mid, back, path.trans run, dest, first, second, before, out, tail, ret, step,
    t.mem, frame, result⟩

end BtcLean.Impl.ISA.RV64.Verify
