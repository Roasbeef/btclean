import BtcLean.Impl.ISA.X86.GetOpRuntime
import BtcLean.Impl.ISA.X86.VerifyDestroy

/-!
  # Runtime responses at the x86-64 verifier's two delete calls

  The callee may reuse its return slot and any dead interpreter storage.
  The caller still needs the six saves, the return address and the canary.
  The first call must also leave the main vector intact for the second.

  Checked claims:
  * Each request follows a checked path to the mapped sized delete.
  * The ABI response preserves the verifier's remaining return obligations.
  * The optional payload goes first. The main vector goes last, and the
    verifier returns the saved Boolean and restores the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {base sp fs canary ret buf cap fresh link ptr size : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- The vector allocation remains owned during the first delete. -/
def withElement (live : Word → Prop) (fresh a : Word) : Prop :=
  live a ∨ (a - fresh).toNat < 24

/-- The checked caller reaches a mapped sized delete with the exact
arguments for this release. -/
def Request (p : Permissions) (base sp link ptr size : Word) (s t : State) : Prop :=
  CheckedTrace p s t ∧ DeleteAt base sp s.fsBase link ptr size s.mem t ∧
  Mapped t.pc coreAMD64SizedDelete t.mem ∧ UserSpan p.executable t.pc coreAMD64SizedDelete.size ∧
  (sp + 1864#64).toNat % 16 = 8 ∧ ptr ≠ 0

/-- A single external response follows a checked release request. -/
def ViaDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp link ptr size : Word) (s t : State) : Prop :=
  ∃ call, Request p base sp link ptr size s call ∧ response call = some t ∧
    GetOp.Resumes live call t

/-- Only an allocated payload requires a response from the runtime. -/
def Payload (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s t : State) : Prop :=
  if buf = 0 then CheckedTrace p s t else
    ViaDelete p (withElement live fresh) response base sp 798 buf cap s t

/-- The runtime can release these two owned allocations in order.
Only reached calls at the mapped symbol need a response. -/
def Releases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s : State) : Prop :=
  (∀ call, Request p base sp 798 buf cap s call →
    ∃ back, response call = some back ∧ GetOp.Resumes (withElement live fresh) call back) ∧
  ∀ mid, Payload p live response base sp fresh buf cap s mid → mid.pc = base + 798 →
    ∀ call, Request p base sp 836 fresh 24 mid call →
      ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- The final caller frame, guard and executable images are live. -/
structure Cleanup (p : Permissions) (live : Word → Prop) (base sp fs canary ret : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The linked verifier prefix can execute. -/
  code : Mapped base part m ∧ UserSpan p.executable base part.size ∧ Span live base part.size
  /-- Sized delete can execute at the linked target. -/
  release : Mapped (base + 0x2cd7f0) coreAMD64SizedDelete m ∧
    UserSpan p.executable (base + 0x2cd7f0) coreAMD64SizedDelete.size ∧
    Span live (base + 0x2cd7f0) coreAMD64SizedDelete.size
  /-- The caller's loads are readable. -/
  access : UserSpan p.readable sp 2632
  /-- The caller can spill its pointer and push each return address. -/
  write : UserSpan p.writable sp 2632
  /-- The active verifier frame and its incoming link stay live. -/
  frame : Span live (sp + 1872#64) 768
  /-- Both requests have a properly aligned stack. -/
  aligned : (sp + 1864#64).toNat % 16 = 8
  /-- The caller's stack satisfies the entry convention. -/
  stack : r 4 = sp + 2632
  /-- The incoming return address is intact. -/
  link : Link p m sp (r 9) ret
  /-- The original registers and guard copy occupy the save area. -/
  saved : Saved m sp canary r
  /-- The guard is readable and agrees with the copy. -/
  key : UserSpan p.readable (fs + 40) 8 ∧ Outside sp (r 9) (fs + 40) 8 ∧
    Span live (fs + 40) 8 ∧ readLE m (fs + 40) 8 = canary

/-- A live read outside the spill and pushed return word survives cleanup. -/
def Retained (live : Word → Prop) (sp : Word) (m heap : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (sp + 1864#64) 104 a n → readLE heap a n = readLE m a n

/-- The saved words and the vector capacity lie above the last spill. -/
theorem Retained.slot (keep : Retained live sp m heap) (frame : Span live (sp + 1872#64) 768)
    (off : Word) (lo : 1968 ≤ off.toNat) (hi : off.toNat + 8 ≤ 2640) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  apply keep
  · have safe := frame.field (off.toNat - 1872) 8 (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : 1872 ≤ off.toNat),
      BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe
    exact safe
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

private theorem canonical {permit : Word → Prop} {a : Word} {n : Nat}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- The linked destination is a canonical user address. -/
theorem Cleanup.target (env : Cleanup p live base sp fs canary ret r m) :
    (base + 0x2cd7f0).toNat < 2 ^ 47 :=
  canonical env.release.2.1 (by decide +kernel)

/-- The checked call reaches a mapped destination with the expected arguments. -/
theorem Cleanup.request (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (path : CheckedTrace p s t) (args : DeleteAt base sp s.fsBase link ptr size s.mem t)
    (nz : ptr ≠ 0) : Request p base sp link ptr size s t := by
  refine ⟨path, args, ?_, ?_, env.aligned, nz⟩
  · rw [args.1]
    exact Eval.preserve path env.release.1 env.release.2.1
  · rw [args.1]
    exact env.release.2.1

/-- The runtime preserves the live part of the verifier after the call
has pushed its link and possibly spilled the capacity. -/
theorem Cleanup.after (env : Cleanup p live base sp fs canary ret r s.mem)
    (ask : Request p base sp link ptr size s t) (keep : Tokenizer.Keeps live t.mem heap) :
    Cleanup p live base sp fs canary ret r heap ∧ Retained live sp s.mem heap := by
  have same : Retained live sp s.mem heap := by
    intro a n safe gap
    exact (keep.read safe).trans (ask.2.1.2.2.2.2.2.2 _ _ gap)
  have value := same.slot env.frame
  refine ⟨⟨⟨keep.mapped env.code.2.2 (Eval.preserve ask.1 env.code.1 env.code.2.1), env.code.2⟩,
    ⟨keep.mapped env.release.2.2 (Eval.preserve ask.1 env.release.1 env.release.2.1),
      env.release.2⟩, env.access, env.write, env.frame, env.aligned, env.stack,
    ⟨env.link.1, env.link.2.1, (value _ (by decide) (by decide)).trans env.link.2.2.1,
      env.link.2.2.2⟩, ?_, env.key.1, env.key.2.1, env.key.2.2.1, ?_⟩, same⟩
  · simp (disch := decide) only [Saved, value]
    exact env.saved
  · exact (same _ _ env.key.2.2.1 (env.key.2.1.1.storeField 1864 104 (by decide))).trans
      env.key.2.2.2

/-- The pushed link supplies the resume PC and the caller regains
its original stack height and thread pointer. -/
theorem Request.resume {back : State} (ask : Request p base sp link ptr size s t)
    (resume : GetOp.Resumes live t back) :
    back.pc = base + link ∧ back.regs 4 = sp + 1872 ∧ back.fsBase = s.fsBase := by
  obtain ⟨_, tls, stack, addr, _⟩ := ask.2.1
  rw [resume.1, resume.2.1, resume.2.2.1, tls, stack, BitVec.add_assoc]
  exact ⟨addr, rfl, rfl⟩

variable {ok : Bool}

/-- A checked payload delete followed by the ABI response restores
the cursor, array bounds, saved verdict and the live caller frame. -/
theorem Cleanup.releaseLive {protect : Word → Prop} {stop item : Word}
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (keeps : ∀ a, live a → protect a)
    (path : CheckedTrace p s t)
    (args : DeleteAt base sp s.fsBase 798 buf cap s.mem t)
    (bp : t.regs 5 = sp + 2624) (start : t.regs 13 = fresh)
    (last : t.regs 3 = stop) (result : t.regs 12 = answer ok) (idx : t.regs 14 = item)
    (nz : buf ≠ 0)
    (runtime : ∀ call, Request p base sp 798 buf cap s call →
      ∃ back, response call = some back ∧ GetOp.Resumes protect call back) :
    ∃ back, ViaDelete p protect response base sp 798 buf cap s back ∧ back.pc = base + 798 ∧
      back.fsBase = s.fsBase ∧ Leaving sp fresh stop ok back.regs ∧ back.regs 14 = item ∧
      Cleanup p live base sp back.fsBase canary ret r back.mem ∧
      Retained protect sp s.mem back.mem := by
  have ask := env.request path args nz
  obtain ⟨back, reply, kept⟩ := runtime t ask
  obtain ⟨whereTo, top, thread⟩ := ask.resume kept
  have saved := kept.2.2.2.1
  have next := (env.after ask (heap := back.mem) (fun a h => kept.2.2.2.2 a (keeps a h))).1
  refine ⟨back, ⟨t, ask, reply, kept⟩, whereTo, thread, ⟨top, (saved 5 (by decide)).trans bp,
    (saved 13 (by decide)).trans start, (saved 3 (by decide)).trans last,
    (saved 12 (by decide)).trans result⟩, (saved 14 (by decide)).trans idx, ?_, ?_⟩
  · rw [thread]
    exact next
  intro a n span gap
  exact (kept.2.2.2.2.read span).trans (args.2.2.2.2.2.2 _ _ gap)

/-- A null pointer skips the first delete. An allocated payload is released
with its capacity, preserving the cursor and the main vector. -/
theorem releasePayload (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 750) (state : Leaving sp fresh (fresh + 24) ok s.regs)
    (read : UserSpan p.readable fresh 24)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ t, Payload p live response base sp fresh buf cap s t ∧ t.pc = base + 798 ∧
      t.fsBase = s.fsBase ∧ Leaving sp fresh (fresh + 24) ok t.regs ∧ t.regs 14 = fresh ∧
      Cleanup p live base sp t.fsBase canary ret r t.mem ∧ Retained live sp s.mem t.mem := by
  obtain ⟨pc, regs, flags, mem, tls⟩ := s
  dsimp only at entry env state value limit
  subst pc
  obtain ⟨_, ⟨site, mid, f, heap, key⟩, path, dest, thread, same, leaving, cursor, data⟩ :=
    destroyOne env.code.1 state read value env.code.2.1
  dsimp only at dest thread same leaving cursor data
  subst site key heap
  by_cases nz : buf = 0
  · simp only [ite_eq_left nz] at path
    refine ⟨⟨base + 798, mid, f, mem, tls⟩, ?_, rfl, rfl, leaving, cursor, env,
      fun _ _ _ _ => rfl⟩
    simpa only [Payload, ite_eq_left nz] using path
  simp only [ite_eq_right nz] at path
  obtain ⟨_, call, more, args, bp, start, last, result, idx⟩ :=
    dropPayload env.code.1 env.write leaving cursor data read limit env.target env.code.2.1
  obtain ⟨back, via, whereTo, thread, leave, idx, next, intact⟩ :=
    Cleanup.releaseLive env (fun _ h => .inl h) (path.trans more) args bp start last result idx
      nz runtime.1
  refine ⟨back, ?_, whereTo, thread, leave, idx, next,
    fun _ _ span => intact _ _ (span.mono (fun _ h => .inl h))⟩
  simpa only [Payload, ite_eq_right nz] using via

/-- At the last array release, the runtime may change its entire
contents. The verifier returns the saved result and restores its
caller, with live reads outside the release spills unchanged. -/
theorem Cleanup.finishArray (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (same : Retained live sp m s.mem)
    (path : CheckedTrace p s t)
    (args : DeleteAt base sp s.fsBase 836 fresh size s.mem t)
    (bp : t.regs 5 = sp + 2624) (result : t.regs 12 = answer ok) (nonnull : fresh ≠ 0)
    (runtime : ∀ call, Request p base sp 836 fresh size s call →
      ∃ back, response call = some back ∧ GetOp.Resumes live call back) :
    ∃ back, ViaDelete p live response base sp 836 fresh size s back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp m t.mem) := by
  have ask := env.request path args nonnull
  obtain ⟨⟨addr, out, flags, mem, key⟩, reply, kept⟩ := runtime _ ask
  obtain ⟨loc, _, thread⟩ := ask.resume kept
  dsimp only at loc thread
  subst addr key
  obtain ⟨last, intact⟩ := env.after ask kept.2.2.2.2
  have frame := (kept.2.2.2.1 5 (by decide)).trans bp
  have verdict := (kept.2.2.2.1 12 (by decide)).trans result
  obtain ⟨before, after, trace, stop, step, link, tls, restored, val, eq⟩ :=
    retire (f := flags) last.code.1 last.access last.key.1 last.key.2.2.2
      last.stack last.link last.saved frame last.code.2.1
  refine ⟨_, ⟨t, ask, reply, kept⟩, before, after, trace, stop, step,
    link, tls, restored, ?_, ?_⟩
  · rw [val, verdict]
    cases ok <;> rfl
  · rw [eq]
    exact fun a n live' gap => (intact a n live' gap).trans (same a n live' gap)

/-- The verifier releases the optional payload and the 24-byte stack
allocation, restores its caller and returns the precomputed Boolean.
Live bytes outside the spill and return slot retain their values. -/
theorem finishOne (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 750) (state : Leaving sp fresh (fresh + 24) ok s.regs)
    (nonnull : fresh ≠ 0) (read : UserSpan p.readable fresh 24)
    (stack : readLE s.mem (sp + 2000#64) 8 = fresh + 24)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ mid back, Payload p live response base sp fresh buf cap s mid ∧
      ViaDelete p live response base sp 836 fresh 24 mid back ∧
      Returns p back (fun t => t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
        t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  obtain ⟨⟨pc, rs, f, heap, tls⟩, first, dest, thread, leaving, cursor, next, same⟩ :=
    releasePayload env entry state read value limit runtime
  dsimp only at dest thread leaving cursor next same
  subst pc tls
  have bound := (same.slot env.frame 2000#64 (by decide) (by decide)).trans stack
  obtain ⟨_, call, path, args, bp, result⟩ :=
    dropHeader next.code.1 next.access next.write leaving cursor nonnull bound
      next.target next.code.2.1
  obtain ⟨back, via, returned⟩ :=
    Cleanup.finishArray next same path args bp result nonnull (runtime.2 _ first rfl)
  exact ⟨_, back, first, via, returned⟩

end BtcLean.Impl.ISA.X86.Verify
