import BtcLean.Impl.ISA.X86.VerifyZeroKeyRead
import BtcLean.Impl.ISA.X86.VerifyZeroKeySavedSecond
import BtcLean.Impl.ISA.X86.VerifySavedPairFirst
import BtcLean.Impl.ISA.X86.VerifySavedPairReleaseFrame

/-!
  # Releasing the saved x86-64 stack with an empty key

  The saved array spans two headers. A nonempty signature owns the
  only payload. The null second header passes without a delete.

  Checked claims:
  * Only a nonempty signature leads to a payload release.
  * The 48-byte array is released before the main destructor.
  * Both main bounds, the result and non-spill reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array bound : Word} {yes : Bool} {s : State}

/-- The first saved slot reaches the cursor increment, after a sized
delete exactly when the signature has bytes. -/
def SavedFirstReleased (signature : List UInt8) (s t : State) : Prop :=
  if signature = [] then CheckedTrace permissions s t else
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer false) (word signature.length) s t

/-- The checked release path frees the saved array after any signature payload. -/
def SavedZeroKeyReleased (signature : List UInt8) (s t : State) : Prop :=
  ∃ first back, SavedFirstReleased signature s first ∧
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 725 vector 48 first back ∧
    CheckedTrace permissions back t

/-- A checked caller spill retains all resources used by cleanup. -/
private theorem spilled {t : State}
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
      (flagRegisters flags) s.mem)
    (path : CheckedTrace permissions s t) (same : Verify.Retained live sp s.mem t.mem) :
    Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
      (flagRegisters flags) t.mem := by
  have value := same.slot env.frame
  refine ⟨⟨Eval.preserve path env.code.1 env.code.2.1, env.code.2⟩,
    ⟨Eval.preserve path env.release.1 env.release.2.1, env.release.2⟩,
    env.access, env.write, env.frame, env.aligned, env.stack,
    ⟨env.link.1, env.link.2.1, (value _ (by decide) (by decide)).trans env.link.2.2.1,
      env.link.2.2.2⟩, ?_, env.key.1, env.key.2.1, env.key.2.2.1, ?_⟩
  · simp (disch := decide) only [Saved, value]
    exact env.saved
  exact (same _ _ env.key.2.2.1 (env.key.2.1.1.storeField 1864 104 (by decide))).trans
    env.key.2.2.2

/-- The first slot leaves the saved end, array size, main frame and
null second header available at the cursor increment. -/
theorem ReleaseFrame.releaseSignature {signature : List UInt8}
    (h : ReleaseFrame flags array bound yes s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48) (stored : ZeroKeyStored s.mem signature) :
    ∃ t, SavedFirstReleased signature s t ∧ t.pc = coreAMD64VerifyScriptBase + 692 ∧
      ReleaseFrame flags array bound yes t ∧ t.regs 14 = vector ∧ t.regs 15 = vector ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ readLE t.mem (sp + 1960#64) 8 = vector + 48 ∧
      Framed s.mem t.mem sp 1968 := by
  have item := stored.1.head
  by_cases none : signature = []
  · simp only [SavedFirstReleased, none, ↓reduceIte] at item ⊢
    have run := skipSavedNull (f := s.flags) (fs := s.fsBase) h.env.code.1 h.env.access
      h.env.write h.bounds start stop (readable (by decide))
      (separate (by decide) (by decide) (by decide)) item.1.1 h.env.code.2.1
    rw [← entry] at run
    obtain ⟨_, t, path, pc, tls, leave, base, pos, same⟩ := run
    have frame : Framed s.mem t.mem sp 1968 := by
      intro a k gap
      rw [same]
      exact (gap.storeField 1960 8 (by decide)).read_store _ _
    have spill : Verify.Retained live sp s.mem t.mem := by
      intro a k _ gap
      rw [same]
      have inside := gap.storeField 96 8 (by decide)
      rw [BitVec.add_assoc] at inside
      exact inside.read_store _ _
    refine ⟨t, path, pc, ⟨spilled h.env path spill, tls.trans h.tls, leave⟩, base, pos, ?_, ?_,
      frame⟩
    · rw [same]
      simp (disch := decide) only [DisjointRead.read_field, size]
    rw [same, Scan.read_eight]
  simp only [SavedFirstReleased, none, ↓reduceIte] at item ⊢
  have run := dropSavedFirst (f := s.flags) (fs := s.fsBase) h.env.code.1
    h.env.access h.env.write h.bounds start (by decide) stop size (readable (by decide))
    (separate (by decide) (by decide) (by decide)) item.1.1 (by decide) item.1.2.2
    h.env.target h.env.code.2.1
  rw [← entry] at run
  obtain ⟨_, call, edge, args, bp, first, last, result, base, pos, width, limit⟩ := run
  obtain ⟨one, pc, current, kept⟩ := h.release edge args (by decide) bp first last result
  have regs := (resume_abi live call 0).2.2.2.1
  exact ⟨_, one, pc, current, (regs 14 (by decide)).trans base, (regs 15 (by decide)).trans pos,
    width, limit, kept⟩

/-- The saved releases and final jump reach the main destructor
with both main bounds and the selected Boolean unchanged. -/
theorem ReleaseFrame.releaseZeroKey {signature : List UInt8}
    (h : ReleaseFrame flags array bound yes s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48) (stored : ZeroKeyStored s.mem signature) :
    ∃ t, SavedZeroKeyReleased signature s t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array bound yes t ∧ Framed s.mem t.mem sp 1968 := by
  obtain ⟨one, first, pc, frame, base, pos, width, limit, kept⟩ :=
    h.releaseSignature entry start stop size stored
  have gap : DisjointRead sp 1968 (vector + 24) 24 := separate (by decide) (by decide) (by decide)
  have zero : readLE one.mem (vector + 24) 8 = 0 := by
    have slot := stored.1.tail.head.1.after (out := one.mem) fun i hi =>
      kept _ _ (gap.field i 8 hi)
    exact slot.1
  have env := frame.env
  have skip := skipSavedSecond (f := one.flags) (fs := one.fsBase) env.code.1 env.access
    frame.bounds base pos limit (readable (by decide)) zero env.code.2.1
  rw [← pc] at skip
  obtain ⟨_, two, path, site, tls, leave, base, pos, same⟩ := skip
  have next : ReleaseFrame flags array bound yes two :=
    ⟨same.symm ▸ env, tls.trans frame.tls, leave⟩
  have env := next.env
  have run := dropSavedArray (size := 48) (f := two.flags) (fs := two.fsBase)
    env.code.1 env.access env.write next.bounds base pos (by decide)
    (by rw [same]; exact width) (by rw [same]; exact limit) env.target env.code.2.1
  rw [← site.trans pc] at run
  obtain ⟨_, arrayCall, edge, args, bp, first', last, result⟩ := run
  obtain ⟨⟨call, ask, reply⟩, pc, fresh, last⟩ :=
    next.release edge args (by decide) bp first' last result
  have jump := afterSavedHeader (f := (resume arrayCall 0).flags)
    (r := (resume arrayCall 0).regs) (fs := (resume arrayCall 0).fsBase)
    fresh.env.code.1 fresh.env.code.2.1
  rw [← pc] at jump
  obtain ⟨_, t, tail, entry, thread, regs, mem⟩ := jump
  have ask' : Request permissions coreAMD64VerifyScriptBase sp 725 vector 48 one call :=
    ⟨path.trans ask.1, by rw [← tls, ← same]; exact ask.2.1, ask.2.2⟩
  refine ⟨t, ⟨one, _, first, ⟨call, ask', reply⟩, tail⟩, entry, ⟨mem.symm ▸ fresh.env,
    thread.trans fresh.tls, regs.symm ▸ fresh.bounds⟩, ?_⟩
  rw [mem]
  intro a k safe
  have more := last _ _ safe
  rw [same] at more
  exact more.trans (kept _ _ safe)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
