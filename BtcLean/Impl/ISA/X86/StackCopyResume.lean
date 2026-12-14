import BtcLean.Impl.ISA.X86.StackCopyRelease

/-!
  # Returning after deleting the old x86-64 stack array

  The delete call pushes its link into the low word of the helper
  frame. The saved area, capacity word, TLS guard and incoming
  link survive the call and the final three header stores.

  Checked claims:
  * The checked call reaches the pinned sized delete with its exact arguments.
  * The helper installs the larger stack and returns through its saved link.
-/
namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Payload (GrowthRequest withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn beginPtr array limit : Word} {n count : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

/-- The linked request supplies the old pointer, its byte count and
the canonical return address pushed by CALL. -/
def ReleaseRequest (p : Permissions) (base sp old : Word) (count : Nat) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = base + 0x33b8e0 ∧ Mapped t.pc coreAMD64SizedDelete t.mem ∧
    UserSpan p.executable t.pc coreAMD64SizedDelete.size ∧
    t.regs 4 = sp ∧ sp.toNat % 16 = 8 ∧ UserSpan p.readable sp 8 ∧
    readLE t.mem sp 8 = base + 433 ∧ (base + 433).toNat < 2 ^ 47 ∧
    t.regs 7 = old ∧ old ≠ 0 ∧ t.regs 6 = word (24 * count)

/-- The runtime responds only as needed at the reached sized delete. -/
def ReleaseRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old : Word) (count : Nat) (s : State) : Prop :=
  ∀ call, ReleaseRequest p base sp old count s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- One reached sized delete and its ABI response connect the
relocation loop to the publishing stores. -/
def ViaRelease (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old : Word) (count : Nat) (s back : State) : Prop :=
  ∃ call, ReleaseRequest p base sp old count s call ∧
    response call = some back ∧ GetOp.Resumes live call back

/-- The sized delete resumes at the loaded continuation with the
capacity, guard, incoming link and nonvolatile registers intact.
The only change to protected memory is the pushed return word. -/
theorem resumeDelete
    (mapped : Mapped base coreAMD64StackCopy m)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (del : Mapped (base + 0x33b8e0) coreAMD64SizedDelete m)
    (fetch : UserSpan p.executable (base + 0x33b8e0) coreAMD64SizedDelete.size)
    (nonnull : beginPtr ≠ 0) (more : 0 < count) (bound : count ≤ 1000)
    (stack : UserSpan p.readable (r 7) 24) (write : UserSpan p.writable sp 8)
    (read : UserSpan p.readable sp 8) (aligned : sp.toNat % 16 = 8)
    (endAt : readLE m (r 7 + 16) 8 = beginPtr + word (24 * count))
    (held : Moving sp beginPtr (beginPtr + word (24 * count)) array
      (beginPtr + word (24 * count)) (array + word (24 * count)) r regs)
    (runtime : ReleaseRuntime p live response base sp beginPtr count
      ⟨base + 333, regs, f, m, fs⟩) :
    ∃ back, ViaRelease p live response base sp beginPtr count
        ⟨base + 333, regs, f, m, fs⟩ back ∧
      back.pc = base + 433 ∧ back.fsBase = fs ∧ back.regs 4 = sp + 8 ∧
      back.regs 13 = r 7 ∧ back.regs 14 = array + word (24 * (count + 1)) ∧
      back.regs 15 = array ∧ Heap.Preserved live sp 8 m back.mem := by
  have target := (fetch.2 0 (by decide +kernel)).1
  rw [BitVec.add_zero] at target
  obtain ⟨_, call, trace, site, seg, rsp, arg, size, dst, finish, start, store⟩ :=
    releaseOld (f := f) (fs := fs) mapped nonnull more bound stack write endAt held target ex
  have link : readLE call.mem sp 8 = base + 433 := by rw [store, Scan.read_eight]
  have ask : ReleaseRequest p base sp beginPtr count ⟨base + 333, regs, f, m, fs⟩ call :=
    ⟨trace, site, by rw [site]; exact Eval.preserve trace del fetch, by rw [site]; exact fetch,
      rsp, aligned, read, link, (ex.2 433 (by decide +kernel)).1, arg, nonnull, size⟩
  obtain ⟨back, reply, resume⟩ := runtime _ ask
  have abi := resume.2.2.2.1
  refine ⟨back, ⟨call, ask, reply, resume⟩, ?_, resume.2.2.1.trans seg, ?_,
    (abi 13 (by decide)).trans dst, (abi 14 (by decide)).trans finish,
    (abi 15 (by decide)).trans start, ?_⟩
  · rw [resume.1, rsp, link]
  · rw [resume.2.1, rsp]
  intro a j span gap
  rw [resume.2.2.2.2.read span, store, gap.read_store]

/-- After the old storage is released, the checked helper publishes
the new vector, checks the canary and returns with the caller's stack
pointer and nonvolatile registers restored. -/
theorem returns_moved
    (mapped : Mapped base coreAMD64StackCopy m)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (code : Span live base coreAMD64StackCopy.size)
    (del : Mapped (base + 0x33b8e0) coreAMD64SizedDelete m)
    (fetch : UserSpan p.executable (base + 0x33b8e0) coreAMD64SizedDelete.size)
    (nonnull : beginPtr ≠ 0) (more : 0 < count) (bound : count ≤ 1000)
    (stack : UserSpan p.readable (r 7) 24) (output : UserSpan p.writable (r 7) 24)
    (endAt : readLE m (r 7 + 16) 8 = beginPtr + word (24 * count))
    (held : Moving sp beginPtr (beginPtr + word (24 * count)) array
      (beginPtr + word (24 * count)) (array + word (24 * count)) r regs)
    (read : UserSpan p.readable sp 120) (write : UserSpan p.writable sp 8)
    (frame : Span live sp 120) (apart : DisjointRead (r 7) 24 sp 120)
    (aligned : sp.toNat % 16 = 8) (top : r 4 = sp + 112)
    (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (tls : UserSpan p.readable (fs + 40) 8) (key : Span live (fs + 40) 8)
    (gap : DisjointRead sp 112 (fs + 40) 8) (safe : DisjointRead (r 7) 24 (fs + 40) 8)
    (guard : readLE m (fs + 40) 8 = canary) (localSaves : Saved m sp canary r)
    (cap : readLE m (sp + 24#64) 8 = word (2 * count))
    (runtime : ReleaseRuntime p live response base sp beginPtr count
      ⟨base + 333, regs, f, m, fs⟩) :
    ∃ back, ViaRelease p live response base sp beginPtr count
        ⟨base + 333, regs, f, m, fs⟩ back ∧
      Returns p back (fun t =>
        t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
        Output.Header t.mem (r 7) array (array + word (24 * (count + 1)))
          (array + word (48 * count)) ∧
        ∀ a k, Span live a k → DisjointRead sp 8 a k → DisjointRead (r 7) 24 a k →
          readLE t.mem a k = readLE m a k) := by
  obtain ⟨⟨addr, next, fl, heap, thread⟩, via, site, seg, rsp, dst, finish, start, stable⟩ :=
    resumeDelete mapped ex del fetch nonnull more bound stack write
      (by simpa using read.field 0 8 (by decide)) aligned endAt held runtime
  dsimp only at site seg rsp dst finish start stable
  subst addr thread
  have ready := stable.mapped code (Eval.Payload.textAway write ex) mapped
  have before : WaitingAt live sp canary (word (2 * count)) r m m :=
    ⟨fun _ _ _ _ => rfl, localSaves, cap⟩
  have now : WaitingAt live sp canary (word (2 * count)) r m heap :=
    before.after frame (fun a j span sep _ => stable a j span (Output.narrow sep (by decide)))
  obtain ⟨_, ⟨pc, rs, flags, out, tlsBase⟩, run, loc, fsOK, cur, header, changed⟩ :=
    installMoved (f := fl) (fs := fs) ready
      (by simpa using read.field 0 112 (by decide)) output rsp dst start finish now.2.2 ex
  dsimp only at loc fsOK cur header changed
  subst pc tlsBase
  have kept (a : Word) (j : Nat) (span : Span live a j) (clear : DisjointRead sp 8 a j)
      (sep : DisjointRead (r 7) 24 a j) : readLE out a j = readLE m a j :=
    (changed a j sep).trans (stable _ _ span clear)
  have caller : readLE out (sp + 112#64) 8 = readLE m (r 4) 8 := by
    rw [top]
    exact kept _ _ (frame.field 112 8 (by decide)) (Output.narrow (link_apart sp) (by decide))
      (apart.field 112 8 (by decide))
  refine ⟨_, via, Returns.prepend run ?_⟩
  obtain ⟨last, t, path, ret, step, result, fsEq, restored, memory⟩ :=
    cleanup (f := flags) (Eval.preserve run ready ex) top cur
      (now.2.1.after frame apart (fun a j _ sep _ => changed a j sep)) read tls
      ((kept _ _ key (Output.narrow gap (by decide)) safe).trans guard) caller link ex
  exact ⟨last, t, path, ret, step, result, fsEq, restored, memory.symm ▸ header,
    memory.symm ▸ kept⟩

end BtcLean.Impl.ISA.X86.StackCopy
