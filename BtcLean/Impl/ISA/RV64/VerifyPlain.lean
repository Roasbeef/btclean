import BtcLean.Impl.ISA.RV64.VerifyShort

/-!
  # Returning a true legacy item without template calls

  With P2SH, WITNESS and CLEANSTACK off, the caller still clears
  the temporary program. It needs no loaded template helper or
  witness vector on this branch.

  Checked claims:
  * The linked verifier takes the direct success branch.
  * A single item survives through the status write and the two
    releases. All protected reads keep their previous values.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s : State} {r regs : Nat → Word}
  {base sp low guard canary fresh buf cap : Word} {live : Word → Prop}
  {response : State → Option State}

/-- With the three flags off, a true stack item leads directly to
the verifier's success decision. Both stack headers survive. -/
theorem routePlain (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 128 base verdictCode.size)
    (ex : TextAccess p base verdictCode.size)
    (read : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0) (witness : r 13 &&& 2048 = 0)
    (bit : readLE m (sp + 8) 8 = 0) (clean : r 13 &&& 256 = 0)
    (truth : TopChoice base sp guard r regs m true s) :
    CheckedArrives p s (fun t =>
      Routed sp low m t.mem ∧ Decision base sp guard r t.mem true t) := by
  obtain ⟨addr, rs, before⟩ := s
  obtain ⟨dest, same, args, yes, ptr, _⟩ := truth
  dsimp only at dest same args yes ptr
  subst addr before
  obtain ⟨⟨pc, next, heap⟩, clear, loc, active, frame, kept, null⟩ :=
    clearProgram (enabled := false) mapped safe write aligned args yes ptr witness ex
  dsimp only at loc active frame kept null
  subst pc
  have text := frame.mapped safe mapped
  have flag := (kept 8 (by decide) (by decide)).trans bit
  obtain ⟨⟨pc, out, mem⟩, select, dest, same, saved⟩ :=
    selectP2SH (p2sh := false) text read aligned active flag ex
  dsimp only at dest same saved
  subst pc mem
  obtain ⟨u, path, decision⟩ := plain text saved.1 (by rw [saved.2.1, clean]) ex
  refine ⟨u, (clear.trans select).trans path, ?_, ?_⟩
  · rw [decision.2.1]
    exact ⟨fun k lo hi => kept k (by omega) hi, fun k lo hi =>
      keeps_upper frame k (by omega) hi, fun a n away _ => frame a n away, null⟩
  · rw [decision.2.1]
    exact decision

/-- For one true stack item with template and policy checks disabled,
the verifier releases the item's two allocations and reports success.
Its path contains no other external calls. -/
theorem finishPlain (text : TemplateText p m low base verdictCode)
    (safe : DisjointRead sp 128 base verdictCode.size)
    (write : Span p.writable sp 720) (witness : r 13 &&& 2048 = 0)
    (bit : readLE m (sp + 8) 8 = 0) (clean : r 13 &&& 256 = 0)
    (truth : TopChoice base sp guard r regs m true s)
    (cleanup : Cleanup p live base sp guard canary r m)
    (key : DisjointRead sp 128 guard 8) (keyLow : DisjointRead low 120 guard 8)
    (one : OneItem p m sp fresh buf cap) (copy : EmptyCopy m sp)
    (item : DisjointRead sp 128 fresh 24) (apart : DisjointRead low 120 fresh 24)
    (slot : StatusSlot p live sp guard fresh (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s (fun out =>
      ∃ heap, Routed sp low m heap ∧ Decided r live heap true out) := by
  have eq := truth.2.1
  subst m
  have aligned : sp.toNat % 8 = 0 := by have := cleanup.aligned; omega
  obtain ⟨t, path, frame, decision⟩ :=
    routePlain (low := low) text.1 safe text.2.1 cleanup.frame.1 write aligned
      witness bit clean truth
  have next := cleanup.routed path frame key keyLow
  have stack := one.routed frame item apart
  have code := text.executed path
  obtain ⟨start, mid, back, run, dest, first, second, before, out, tail, ret, step, result⟩ :=
    returnDecision next code.1 code.2.1 decision (copy.routed frame) frame.2.2.2 stack slot
      (fun entry prefixRun => runtime entry (path.trans prefixRun))
  exact ⟨start, mid, back, path.trans run, dest, first, second, before, out, tail, ret, step,
    t.mem, frame, result⟩

end BtcLean.Impl.ISA.RV64.Verify
