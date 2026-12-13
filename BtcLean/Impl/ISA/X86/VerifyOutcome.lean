import BtcLean.Impl.ISA.X86.VerifyRelease

/-!
  # The x86-64 caller after a one-element verdict

  A template check may write below the saved canary. The last stores
  after the optional status update lie below the main stack header.
  This separation keeps the capacity and the release arguments intact.

  Checked claims:
  * The status reaches the caller through the sized deletes.
  * The verifier restores its caller and preserves live reads outside
    the verifier stack and status field.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead readLE_store32)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {base sp fs canary ret buf cap fresh err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- The main allocation has one readable element. Its allocation
bounds and the payload fields suffice to compute both delete sizes. -/
def OneItem (p : Permissions) (m : Memory) (sp fresh buf cap : Word) : Prop :=
  fresh ≠ 0 ∧ UserSpan p.readable fresh 24 ∧ readLE m (sp + 2000#64) 8 = fresh + 24 ∧
  readLE m fresh 8 = buf ∧ readLE m (fresh + 16) 8 = buf + cap

/-- The status store follows a path that preserves the saved words and
capacity. Subsequent spills lie below the main vector. -/
def Routed (m heap : Memory) (sp err code : Word) : Prop :=
  ∃ before, Framed m before sp 2568 ∧
    readLE before (sp + 2000#64) 8 = readLE m (sp + 2000#64) 8 ∧
    Framed (report before err code) heap sp 1968

/-- The only visible write outside the frame is the optional error code. -/
theorem Routed.preserved (route : Routed m heap sp err code) : Preserved sp err m heap := by
  obtain ⟨_, frame, _, spill⟩ := route
  exact (Preserved.ofFrame frame (by decide)).trans
    ((report_preserved _ sp err code).trans (Preserved.ofFrame spill (by decide)))

/-- The error output, when present, holds the low 32 bits of the status. -/
theorem Routed.status (route : Routed m heap sp err code) (slot : Status p sp err)
    (nz : err ≠ 0) : (readLE heap err 4).truncate 32 = code.truncate 32 := by
  obtain ⟨_, _, _, spill⟩ := route
  rw [spill _ _ (stackPrefix (slot nz).2.flip (by decide)), report, ite_eq_right nz,
    readLE_store32]

/-- The status and other spills leave the saved registers and canary intact. -/
theorem Routed.saved (route : Routed m heap sp err code) (slot : Status p sp err)
    (old : Saved m sp canary r) : Saved heap sp canary r := by
  obtain ⟨_, frame, _, spill⟩ := route
  apply Saved.after _ (fun a n gap => spill a n (fun i hi =>
    le_trans (by decide : 1968 ≤ 2568) (gap i hi)))
  simp (disch := decide) only [Saved, report_read slot]
  exact old.after frame

/-- The caller's cached capacity and the two reads of the vector allocation
survive the status store and both groups of spills. -/
theorem Routed.one (route : Routed m heap sp err code) (slot : Status p sp err)
    (item : OneItem p m sp fresh buf cap) (away : Outside sp err fresh 24) :
    OneItem p heap sp fresh buf cap := by
  have field (i : Nat) (fits : i + 8 ≤ 24) :=
    route.preserved _ _ ⟨away.1.field i 8 fits, fun nz => (away.2 nz).field i 8 fits⟩
  have start : readLE heap fresh 8 = readLE m fresh 8 := by simpa using field 0 (by decide)
  obtain ⟨_, _, same, spill⟩ := route
  obtain ⟨nz, read, size, ptr, last⟩ := item
  refine ⟨nz, read, ?_, start.trans ptr, (field 16 (by decide)).trans last⟩
  have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := by
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [spill _ _ gap, report_read slot _ _ _ _ (by decide), same, size]

/-- The prelude to destruction preserves the linked code, guard and
return slot required by the shared epilogue. -/
theorem Cleanup.routed (env : Cleanup p live base sp fs canary ret r s.mem)
    (path : CheckedTrace p s t) (route : Routed s.mem t.mem sp (r 9) code)
    (slot : Status p sp (r 9)) : Cleanup p live base sp fs canary ret r t.mem :=
  ⟨⟨Eval.preserve path env.code.1 env.code.2.1, env.code.2⟩,
    ⟨Eval.preserve path env.release.1 env.release.2.1, env.release.2⟩,
    env.access, env.write, env.frame, env.aligned, env.stack,
    env.link.after route.preserved, route.saved slot env.saved, env.key.1, env.key.2.1,
    env.key.2.2.1, (route.preserved _ _ env.key.2.1).trans env.key.2.2.2⟩

/-- The caller observes the verdict and optional status. Live data outside
the verifier's own writable regions is unchanged. -/
def Decided (r : Nat → Word) (live : Word → Prop) (m : Memory)
    (sp fs ret code : Word) (ok : Bool) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = answer ok ∧
  (r 9 ≠ 0 → (readLE t.mem (r 9) 4).truncate 32 = code.truncate 32) ∧
  ∀ a n, Span live a n → Outside sp (r 9) a n → readLE t.mem a n = readLE m a n

/-- The checked path to the destructor is followed by at most two
release calls and the actual return instruction. -/
def ThroughCleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s : State) (post : State → Prop) : Prop :=
  ∃ start mid back, CheckedTrace p s start ∧ start.pc = base + 750 ∧
    Payload p live response base sp fresh buf cap start mid ∧
    ViaDelete p live response base sp 836 fresh 24 mid back ∧ Returns p back post

/-- The status and verdict at the destructor survive all deallocations.
The only external responses are the reached calls to sized delete. -/
theorem returnDecision (env : Cleanup p live base sp fs canary ret r s.mem)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (item : OneItem p s.mem sp fresh buf cap) (away : Outside sp (r 9) fresh 24)
    (path : CheckedTrace p s t) (entry : t.pc = base + 750) (thread : t.fsBase = fs)
    (leave : Leaving sp fresh (fresh + 24) ok t.regs)
    (route : Routed s.mem t.mem sp (r 9) code)
    (runtime : Releases p live response base sp fresh buf cap t) :
    ThroughCleanup p live response base sp fresh buf cap s
      (Decided r live s.mem sp fs ret code ok) := by
  subst fs
  obtain ⟨nz, read, size, ptr, limit⟩ := route.one slot item away
  obtain ⟨mid, back, payload, release, before, out, trace, stop, step, link, tls,
      restored, result, same⟩ :=
    finishOne (env.routed path route slot) entry leave nz read size ptr limit runtime
  refine ⟨t, mid, back, path, entry, payload, release, before, out, trace, stop, step,
    link, tls, restored, result, ?_, ?_⟩
  · intro h
    rw [same _ _ (keep h) ((slot h).2.flip.storeField 1864 104 (by decide))]
    exact route.status slot h
  · intro a n span outside
    exact (same a n span (outside.1.storeField 1864 104 (by decide))).trans
      (route.preserved a n outside)

end BtcLean.Impl.ISA.X86.Verify
