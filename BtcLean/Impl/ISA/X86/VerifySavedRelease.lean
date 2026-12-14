import BtcLean.Impl.ISA.X86.VerifySavedDestroy
import BtcLean.Impl.ISA.X86.VerifySavedDecision

/-!
  # The two saved stack release responses on x86-64

  The saved payload goes first, then its header. Both responses
  keep the main stack live until the verifier starts destroying it.

  Checked claims:
  * The first response resumes at offset 692 with both size and
    end spills intact and the verdict in R12.
  * The second response resumes at offset 725. Its jump restores
    the path to the existing main stack destructor.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {base sp fs canary ret buf src dst ptr : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State} {ok : Bool}

/-- The two reached sized deletes preserve all earlier allocations
still in use and the verifier's active caller frame. -/
def SavedReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src dst ptr : Word) (s : State) : Prop :=
  (∀ call, Request p base sp 692 ptr 1 s call →
    ∃ back, response call = some back ∧ GetOp.Resumes (vectorLive live buf src dst) call back) ∧
  ∀ mid, ViaDelete p (vectorLive live buf src dst) response base sp 692 ptr 1 s mid →
    mid.pc = base + 692 → ∀ call, Request p base sp 725 dst 24 mid call →
      ∃ back, response call = some back ∧ GetOp.Resumes (sourceLive live buf src) call back

private theorem restore {call : State} {entry arg n : Word} {outer : Word → Prop}
    (h : Request p base sp entry arg n s call) (resume : GetOp.Resumes outer call t)
    (bp : call.regs 5 = sp + 2624) (first : call.regs 13 = src)
    (last : call.regs 3 = src + 24) (verdict : call.regs 12 = answer ok) :
    Leaving sp src (src + 24) ok t.regs := by
  have regs := resume.2.2.2.1
  exact ⟨(h.resume resume).2.1, (regs 5 (by decide)).trans bp, (regs 13 (by decide)).trans first,
    (regs 3 (by decide)).trans last, (regs 12 (by decide)).trans verdict⟩

/-- After the first release, the linked code can reload the end and
size from the preserved caller frame. Its main stack stays live. -/
theorem releaseSavedPayload (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 645) (state : Leaving sp src (src + 24) ok s.regs)
    (start : s.regs 14 = dst) (stop : readLE s.mem (sp + 1928#64) 8 = dst + 24)
    (size : readLE s.mem (sp + 1952#64) 8 = 24) (read : UserSpan p.readable dst 24)
    (apart : DisjointRead sp 2632 dst 24) (value : readLE s.mem dst 8 = ptr)
    (nz : ptr ≠ 0) (cap : readLE s.mem (dst + 16) 8 = ptr + 1)
    (runtime : SavedReleases p live response base sp buf src dst ptr s) :
    ∃ t, ViaDelete p (vectorLive live buf src dst) response base sp 692 ptr 1 s t ∧
      t.pc = base + 692 ∧ t.fsBase = s.fsBase ∧ Leaving sp src (src + 24) ok t.regs ∧
      t.regs 14 = dst ∧ t.regs 15 = dst ∧ readLE t.mem (sp + 1952#64) 8 = 24 ∧
      readLE t.mem (sp + 1960#64) 8 = dst + 24 ∧
      Cleanup p live base sp t.fsBase canary ret r t.mem ∧
      Retained (sourceLive live buf src) sp s.mem t.mem := by
  obtain ⟨pc, regs, fl, m, tls⟩ := s
  dsimp only at entry state start stop size value cap env
  subst pc
  obtain ⟨_, call, path, args, bp, first, last, verdict, vec, cursor, length, finish⟩ :=
    dropSavedPayload env.code.1 env.access env.write state start stop size read apart
      value nz cap env.target env.code.2.1
  have ask := Cleanup.request env path args nz
  obtain ⟨back, reply, resume⟩ := runtime.1 call ask
  obtain ⟨whereTo, _, thread⟩ := ask.resume resume
  have saved := resume.2.2.2.1
  have keep := resume.2.2.2.2
  have frame : Span (vectorLive live buf src dst) (sp + 1872#64) 768 :=
    (sourceSpan env.frame).mono (fun _ h => .inl h)
  have len := keep.read (frame.field 80 8 (by decide))
  have endPtr := keep.read (frame.field 88 8 (by decide))
  rw [BitVec.add_assoc] at len endPtr
  refine ⟨back, ⟨call, ask, reply, resume⟩, whereTo, thread,
    restore ask resume bp first last verdict,
    (saved 14 (by decide)).trans vec, (saved 15 (by decide)).trans cursor,
    len.trans length, endPtr.trans finish, ?_, ?_⟩
  · rw [thread]
    exact (env.after ask (heap := back.mem) (fun a h => keep a (.inl (.inl (.inl h))))).1
  · intro a k span gap
    exact (keep.read (span.mono (fun _ h => .inl h))).trans (args.2.2.2.2.2.2 _ _ gap)

/-- The verifier releases the saved payload and header and reaches
the main destructor with the original main stack and saved result. -/
theorem releaseSaved (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 645) (state : Leaving sp src (src + 24) ok s.regs)
    (start : s.regs 14 = dst) (stop : readLE s.mem (sp + 1928#64) 8 = dst + 24)
    (size : readLE s.mem (sp + 1952#64) 8 = 24) (read : UserSpan p.readable dst 24)
    (apart : DisjointRead sp 2632 dst 24) (value : readLE s.mem dst 8 = ptr)
    (nz : ptr ≠ 0) (cap : readLE s.mem (dst + 16) 8 = ptr + 1) (valid : dst ≠ 0)
    (runtime : SavedReleases p live response base sp buf src dst ptr s) :
    ∃ mid back t, ViaDelete p (vectorLive live buf src dst) response base sp 692 ptr 1 s mid ∧
      ViaDelete p (sourceLive live buf src) response base sp 725 dst 24 mid back ∧
      CheckedTrace p back t ∧ t.pc = base + 750 ∧ t.fsBase = s.fsBase ∧
      Leaving sp src (src + 24) ok t.regs ∧ Cleanup p live base sp t.fsBase canary ret r t.mem ∧
      Retained (sourceLive live buf src) sp s.mem t.mem := by
  obtain ⟨⟨pc, rs, fl, mem, tls⟩, first, loc, thread, leave, vec, cursor,
      len, endPtr, next, keep⟩ :=
    releaseSavedPayload env entry state start stop size read apart value nz cap runtime
  dsimp only at loc thread leave vec cursor len endPtr next
  subst pc tls
  obtain ⟨_, call, path, args, bp, beginPtr, last, result⟩ :=
    dropSavedHeader next.code.1 next.access next.write leave vec cursor valid len endPtr
      next.target next.code.2.1
  have ask := Cleanup.request next path args valid
  obtain ⟨⟨addr, regs, flags, heap, seg⟩, reply, resume⟩ := runtime.2 _ first rfl call ask
  obtain ⟨dest, _, thread⟩ := ask.resume resume
  dsimp only at dest thread
  subst addr seg
  have left := restore ask resume bp beginPtr last result
  have final := (next.after ask (heap := heap)
    (fun a h => resume.2.2.2.2 a (.inl (.inl h)))).1
  obtain ⟨_, t, jump, site, tls, saved, same⟩ :=
    afterSavedHeader (r := regs) (f := flags) (fs := s.fsBase) final.code.1 final.code.2.1
  refine ⟨_, _, t, first, ⟨call, ask, reply, resume⟩, jump, site, tls, ?_, ?_, ?_⟩
  · rw [saved]
    exact left
  · rw [same, tls]
    exact final
  · intro a k span gap
    rw [same]
    exact (resume.2.2.2.2.read span).trans
      ((args.2.2.2.2.2.2 _ _ gap).trans (keep _ _ span gap))

end BtcLean.Impl.ISA.X86.Verify
