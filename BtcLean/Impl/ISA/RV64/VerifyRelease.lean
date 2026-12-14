import BtcLean.Impl.ISA.RV64.VerifyDestroy

/-!
  # Returning after freeing one RV64 Script stack element

  The first delete is optional. Both calls require the pinned sized
  delete entry, an aligned stack, the expected link, address and size.
  The runtime can overwrite freed storage and volatile registers.

  Checked claims:
  * A null buffer takes no external step before the outer release.
  * Otherwise the buffer goes first and the element stays live.
  * After the outer release the saved registers and canary suffice
    to retire the return with the verdict computed before cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- The vector allocation remains owned during the first delete. -/
def withElement (live : Word → Prop) (fresh a : Word) : Prop :=
  live a ∨ (a - fresh).toNat < 24

/-- The checked caller reaches a mapped sized delete with the exact
arguments for this release. -/
def Request (p : Permissions) (base sp link ptr size : Word) (s t : State) : Prop :=
  CheckedTrace p s t ∧ DeleteAt base link ptr size s.mem t ∧
  Text.Mapped t.pc coreRV64SizedDelete t.mem ∧ TextAccess p t.pc coreRV64SizedDelete.size ∧
  t.regs 2 = sp ∧ sp.toNat % 16 = 0 ∧ ptr ≠ 0

/-- A single external response follows a checked release request. -/
def ViaDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp link ptr size : Word) (s t : State) : Prop :=
  ∃ call, Request p base sp link ptr size s call ∧ response call = some t ∧
    GetOp.Resumes live call t

/-- Only an allocated payload requires a response from the runtime. -/
def Payload (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s t : State) : Prop :=
  if buf = 0 then CheckedTrace p s t else
    ViaDelete p (withElement live fresh) response base sp 448 buf cap s t

/-- The runtime can release these two owned allocations in order.
Only reached calls at the mapped symbol need a response. -/
def Releases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s : State) : Prop :=
  (∀ call, Request p base sp 448 buf cap s call →
    ∃ back, response call = some back ∧ GetOp.Resumes (withElement live fresh) call back) ∧
  ∀ mid, Payload p live response base sp fresh buf cap s mid → mid.pc = base + 448 →
    ∀ call, Request p base sp 472 fresh 24 mid call →
      ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- The verifier and sized delete remain loaded. The live set also
protects the save area and the stack protector word across both calls. -/
structure Cleanup (p : Permissions) (live : Word → Prop) (base sp guard canary : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The linked verifier prefix can execute. -/
  code : Text.Mapped base part m ∧ TextAccess p base part.size ∧ Span live base part.size
  /-- Sized delete can execute at the linked target. -/
  release : Text.Mapped (base + 0x20926c) coreRV64SizedDelete m ∧
    TextAccess p (base + 0x20926c) coreRV64SizedDelete.size ∧
    Span live (base + 0x20926c) coreRV64SizedDelete.size
  /-- The caller frame remains readable and protected. -/
  frame : Span p.readable sp 720 ∧ Span live sp 720
  /-- Both calls have a properly aligned stack. -/
  aligned : sp.toNat % 16 = 0
  /-- The caller's link and stack satisfy the entry convention. -/
  caller : r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1
  /-- The original registers and guard copy occupy the save area. -/
  saved : Saved m sp canary r
  /-- The guard is readable and agrees with the copy. -/
  key : DataAccess p.readable guard 8 ∧ Span live guard 8 ∧ readLE m guard 8 = canary

/-- The release contract protects every verifier stack slot. -/
theorem stackKept {lo : Nat} (keep : Tokenizer.Keeps live m heap) (frame : Span live sp 720) :
    Keeps sp lo 720 m heap := by
  intro off _ high
  apply keep.read
  simpa using frame.field off.toNat 8 high

/-- A release that preserves live bytes preserves all remaining return
obligations in the verifier. -/
theorem Cleanup.after (env : Cleanup p live base sp guard canary r m)
    (keep : Tokenizer.Keeps live m heap) : Cleanup p live base sp guard canary r heap :=
  ⟨⟨keep.mapped env.code.2.2 env.code.1, env.code.2⟩,
    ⟨keep.mapped env.release.2.2 env.release.1, env.release.2⟩,
    env.frame, env.aligned, env.caller, env.saved.after (stackKept keep env.frame.2),
    env.key.1, env.key.2.1, (keep.read env.key.2.1).trans env.key.2.2⟩

/-- A reached delete at the loaded entry has a valid calling frame. -/
theorem Cleanup.request (env : Cleanup p live base sp guard canary r s.mem)
    (path : CheckedTrace p s t) (args : DeleteAt base link ptr size s.mem t)
    (top : t.regs 2 = sp) (nz : ptr ≠ 0) : Request p base sp link ptr size s t := by
  refine ⟨path, args, ?_, ?_, top, env.aligned, nz⟩
  · rw [args.1, args.2.2.2.2]
    exact env.release.1
  · rw [args.1]
    exact env.release.2.1

/-- A delete response preserves the verdict and verifier registers. -/
theorem Leaving.resumed (state : Leaving r sp guard verdict s.regs)
    (back : GetOp.Resumes live s t) : Leaving r sp guard verdict t.regs := by
  rcases state with ⟨top, gp, tp, key, result⟩
  exact ⟨(back.2.1 2 (by decide)).trans top, (back.2.1 3 (by decide)).trans gp,
    (back.2.1 4 (by decide)).trans tp, (back.2.1 24 (by decide)).trans key,
    (back.2.1 21 (by decide)).trans result⟩

/-- The two ways to enter the main stack destructor are the empty
copy branch and the return from releasing the saved vector. -/
def MainEntry (base : Word) (s : State) : Prop :=
  (s.pc = base + 380 ∧ s.regs 23 = 0 ∧ s.regs 22 = 0) ∨ s.pc = base + 424

/-- The first release is present exactly when the top element owns
storage. Either way the cursor advances to the allocation's last slot. -/
theorem releaseAtMain (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Single s.mem sp fresh)
    (read : Span p.readable fresh 24) (aligned : fresh.toNat % 8 = 0)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ t, Payload p live response base sp fresh buf cap s t ∧ t.pc = base + 448 ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = fresh + 24 ∧
      Tokenizer.Keeps live s.mem t.mem := by
  obtain ⟨pc, rs, mem⟩ := s
  dsimp only [MainEntry] at entry
  dsimp only at env state stack value limit
  have top : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have start : DataAccess p.readable fresh 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  have select : CheckedArrives p ⟨pc, rs, mem⟩ (fun t =>
      t.pc = (if buf = 0 then base + 448 else base + 436) ∧ t.mem = mem ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = fresh + 24 ∧
      t.regs 10 = buf) := by
    rcases entry with ⟨h, empty, finish⟩ | h <;> subst pc
    · exact destroyOne env.code.1 env.frame.1 top state empty finish stack start value env.code.2.1
    exact destroyMain env.code.1 env.frame.1 top state stack start value env.code.2.1
  obtain ⟨⟨site, mid, out⟩, path, dest, same, leaving, cursor, end', data⟩ := select
  dsimp only at dest same leaving cursor end' data
  subst site out
  by_cases nz : buf = 0
  · simp only [ite_eq_left nz] at path
    refine ⟨⟨base + 448, mid, mem⟩, ?_, rfl, leaving, cursor, end', fun _ _ => rfl⟩
    simpa only [Payload, ite_eq_left nz] using path
  simp only [ite_eq_right nz] at path
  obtain ⟨call, more, args, intact, idx, stop⟩ :=
    dropPayload env.code.1 leaving cursor end' data
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide)) limit env.code.2.1
  have ask := env.request (path.trans more) args intact.1 nz
  obtain ⟨back, reply, kept⟩ := runtime.1 call ask
  refine ⟨back, ?_, kept.1.trans args.2.1, Leaving.resumed intact kept,
    (kept.2.1 8 (by decide)).trans idx, (kept.2.1 9 (by decide)).trans stop,
    fun a h => (kept.2.2 a (.inl h)).trans (congrFun args.2.2.2.2 a)⟩
  rw [Payload, ite_eq_right nz]
  exact ⟨call, ask, reply, kept⟩

/-- When the copy is empty, the verifier reaches the end of the
payload release with the stack cursors and verdict preserved. -/
theorem releasePayload (env : Cleanup p live base sp guard canary r s.mem)
    (entry : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0) (stack : Single s.mem sp fresh)
    (read : Span p.readable fresh 24) (aligned : fresh.toNat % 8 = 0)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ t, Payload p live response base sp fresh buf cap s t ∧ t.pc = base + 448 ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = fresh + 24 ∧
      Tokenizer.Keeps live s.mem t.mem := by
  exact releaseAtMain env (.inl ⟨entry, empty, finish⟩) state stack read aligned value limit runtime

/-- The main stack allocation is released once, after the optional
payload. The actual return restores the caller and preserves all live
bytes. The error output survives when its four bytes are live. -/
theorem finishAtMain (env : Cleanup p live base sp guard canary r s.mem)
    (entry : MainEntry base s) (state : Leaving r sp guard verdict s.regs)
    (stack : Single s.mem sp fresh)
    (nz : fresh ≠ 0) (read : Span p.readable fresh 24) (aligned : fresh.toNat % 8 = 0)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ mid back, Payload p live response base sp fresh buf cap s mid ∧
      ViaDelete p live response base sp 472 fresh 24 mid back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨⟨pc, rs, mem⟩, first, dest, leaving, cursor, stop, same⟩ :=
    releaseAtMain env entry state stack read aligned value limit runtime
  dsimp only at dest leaving cursor stop same
  subst pc
  have next := env.after same
  have top : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have slots : Single mem sp fresh := by
    have kept := stackKept (lo := 0) same env.frame.2
    unfold Keeps at kept
    simpa (disch := decide) only [Single, kept] using stack
  obtain ⟨call, path, args, intact⟩ :=
    dropHeader next.code.1 next.frame.1 top leaving slots cursor stop nz next.code.2.1
  have ask := next.request path args intact.1 nz
  obtain ⟨⟨addr, out, final⟩, reply, kept⟩ := runtime.2 _ first rfl call ask
  have loc := kept.1.trans args.2.1
  dsimp only at loc
  subst addr
  refine ⟨_, _, first, ⟨call, ask, reply, kept⟩, ?_⟩
  have stable : Tokenizer.Keeps live s.mem final := fun a h =>
    (kept.2.2 a h).trans ((congrFun args.2.2.2.2 a).trans (same a h))
  have last := env.after stable
  obtain ⟨here, gp, tp, key, result⟩ := Leaving.resumed intact kept
  obtain ⟨before, after, trace, ret, step, link, restored, val, eq⟩ :=
    retire last.code.1 last.frame.1 top last.caller.1 last.caller.2 here gp tp key last.saved
      last.key.1 last.key.2.2 last.code.2.1
  exact ⟨before, after, trace, ret, step, link, restored, val.trans result, eq.symm ▸ stable⟩

/-- With an empty copy the main stack destructor returns the
original verdict and restores the caller's registers. -/
theorem finishOne (env : Cleanup p live base sp guard canary r s.mem)
    (entry : s.pc = base + 380) (state : Leaving r sp guard verdict s.regs)
    (empty : s.regs 23 = 0) (finish : s.regs 22 = 0) (stack : Single s.mem sp fresh)
    (nz : fresh ≠ 0) (read : Span p.readable fresh 24) (aligned : fresh.toNat % 8 = 0)
    (value : readLE s.mem fresh 8 = buf) (limit : readLE s.mem (fresh + 16) 8 = buf + cap)
    (runtime : Releases p live response base sp fresh buf cap s) :
    ∃ mid back, Payload p live response base sp fresh buf cap s mid ∧
      ViaDelete p live response base sp 472 fresh 24 mid back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  exact finishAtMain env (.inl ⟨entry, empty, finish⟩) state stack nz read aligned value limit
    runtime

end BtcLean.Impl.ISA.RV64.Verify
