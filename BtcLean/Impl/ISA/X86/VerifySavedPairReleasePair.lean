import BtcLean.Impl.ISA.X86.VerifySavedPairReleaseFrame

/-!
  # Releasing both P2SH payloads and the saved vector

  The two saved copies came from distinct pushes. Each is
  released using the length in its own slot. The real spill
  area records the saved end and the full allocation size.

  Checked claims:
  * Both payloads and the 48-byte array are released in order.
  * The main destructor receives the original bounds and result.
  * Every write stays below the active vector.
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

variable {flags : Script.Flags} {array : Word} {s t u : State}

variable {bound : Word} {yes : Bool}

/-- The saved releases and final jump reach the main destructor
with both main bounds and the selected Boolean unchanged. -/
theorem ReleaseFrame.releasePair {signature key : List UInt8}
    (h : ReleaseFrame flags array bound yes s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48) (stored : Stored s.mem signature key) :
    ∃ t, SavedReleased signature key s t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array bound yes t ∧ Framed s.mem t.mem sp 1968 := by
  have sig : Core.Output.Holds s.mem vector (buffer false)
      (buffer false + word signature.length) signature := by
    simpa [word] using stored.1 0 (by simp)
  have pub : Core.Output.Holds s.mem (vector + 24) (buffer true)
      (buffer true + word key.length) key := stored.1 1 (by simp)
  have run := dropSavedFirst (f := s.flags) (fs := s.fsBase) h.env.code.1
    h.env.access h.env.write h.bounds start (by decide) stop size (readable (by decide))
    (separate (by decide) (by decide) (by decide)) sig.1.1 (by decide) sig.1.2.2
    h.env.target h.env.code.2.1
  rw [← entry] at run
  obtain ⟨_, call, edge, args, bp, first, last, result, base, pos, width, limit⟩ := run
  obtain ⟨one, pc, current, kept⟩ := h.release edge args (by decide) bp first last result
  have regs := (resume_abi live call 0).2.2.2.1
  have gap : DisjointRead sp 1968 (vector + 24) 24 := separate (by decide) (by decide) (by decide)
  have slot := pub.1.after (out := (resume call 0).mem) fun i hi => kept _ _ (gap.field i 8 hi)
  have env := current.env
  have run := dropSavedSecond (f := (resume call 0).flags) (fs := (resume call 0).fsBase)
    env.code.1 env.access env.write current.bounds ((regs 14 (by decide)).trans base)
    ((regs 15 (by decide)).trans pos) (by decide) limit width (readable (by decide))
    slot.1 (by decide) slot.2.2 env.target env.code.2.1
  rw [← pc] at run
  obtain ⟨_, keyCall, edge, args, bp, first, last, result, base, pos, width, limit⟩ := run
  obtain ⟨two, pc, next, more⟩ := current.release edge args (by decide) bp first last result
  have regs := (resume_abi live keyCall 0).2.2.2.1
  have env := next.env
  have run := dropSavedArray (f := (resume keyCall 0).flags) (fs := (resume keyCall 0).fsBase)
    env.code.1 env.access env.write next.bounds ((regs 14 (by decide)).trans base)
    ((regs 15 (by decide)).trans pos) (by decide) width limit env.target env.code.2.1
  rw [← pc] at run
  obtain ⟨_, arrayCall, edge, args, bp, first, last, result⟩ := run
  obtain ⟨freed, pc, fresh, last⟩ := next.release edge args (by decide) bp first last result
  have jump := afterSavedHeader (f := (resume arrayCall 0).flags)
    (r := (resume arrayCall 0).regs) (fs := (resume arrayCall 0).fsBase)
    fresh.env.code.1 fresh.env.code.2.1
  rw [← pc] at jump
  obtain ⟨_, t, path, entry, tls, regs, same⟩ := jump
  refine ⟨t, ⟨_, _, _, one, two, freed, path⟩, entry, ⟨same.symm ▸ fresh.env,
    tls.trans fresh.tls, regs.symm ▸ fresh.bounds⟩, ?_⟩
  rw [same]
  exact fun a k safe => (last _ _ safe).trans ((more _ _ safe).trans (kept _ _ safe))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
