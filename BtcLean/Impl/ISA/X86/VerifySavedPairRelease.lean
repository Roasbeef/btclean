import BtcLean.Impl.ISA.X86.VerifySavedPairCursor

/-!
  # The three saved allocations are released in order

  A checked first payload release leaves the second header
  outside the verifier spills. The next iteration reads only
  that header. The final release uses the 48-byte array size.

  Checked claims:
  * Both payload calls and the array call use the reached saved items.
  * Control reaches +750 with the same main bounds and false verdict.
  * Writes on the whole path stay below the active vector.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

/-- After the public-key release, the two-element header allocation
is released once and control reaches the main destructor. -/
theorem SavedCursor.finishSaved
    (h : SavedCursor flags array (vector + 24) s) :
    ∃ back t, ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 725 vector 48
      s back ∧ CheckedTrace permissions back t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      Unwinding flags array t ∧ Framed s.mem t.mem sp 1968 := by
  have env := h.frame.env
  have run := dropSavedArray (f := s.flags) (fs := s.fsBase) env.code.1
    env.access env.write h.frame.bounds h.start h.slot (by decide) h.size h.stop
    env.target env.code.2.1
  rw [← h.pc] at run
  obtain ⟨_, call, edge, args, bp, first, last, no⟩ := run
  obtain ⟨via, pc, fresh, keep⟩ := h.frame.release edge args (by decide) bp first last no
  have jump := afterSavedHeader (f := (resume call 0).flags) (r := (resume call 0).regs)
    (fs := (resume call 0).fsBase) fresh.env.code.1 fresh.env.code.2.1
  rw [← pc] at jump
  obtain ⟨_, t, path, entry, tls, regs, same⟩ := jump
  exact ⟨resume call 0, t, via, path, entry, ⟨same.symm ▸ fresh.env, tls.trans fresh.tls,
    regs.symm ▸ fresh.bounds⟩, same.symm ▸ keep⟩

/-- The three deletes use both saved payloads in order and then
their header array. The final jump starts from the third reply. -/
def SavedReleased (signature key : List UInt8) (s t : State) : Prop :=
  ∃ first second back,
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer false) (word signature.length) s first ∧
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer true) (word key.length) first second ∧
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 725 vector 48 second back ∧
    CheckedTrace permissions back t

/-- Destruction of the saved pair reaches the main vector while
preserving the original false result and all non-spill reads. -/
theorem Unwinding.releasePair {signature key : List UInt8}
    (h : Unwinding flags array s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48) (stored : Stored s.mem signature key) :
    ∃ t, SavedReleased signature key s t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      Unwinding flags array t ∧ Framed s.mem t.mem sp 1968 := by
  have sig : Core.Output.Holds s.mem vector (buffer false)
      (buffer false + word signature.length) signature := by
    simpa [word] using stored.1 0 (by simp)
  have pub : Core.Output.Holds s.mem (vector + 24) (buffer true)
      (buffer true + word key.length) key := stored.1 1 (by simp)
  obtain ⟨first, one, current, kept⟩ := h.firstSaved entry start stop size sig
  have gap : DisjointRead sp 1968 (vector + 24) 24 := separate (by decide) (by decide) (by decide)
  have slot := pub.1.after (out := first.mem) fun i hi => kept _ _ (gap.field i 8 hi)
  obtain ⟨second, two, next, more⟩ := current.secondSaved (key := key) slot
  obtain ⟨back, t, freed, jump, pc, done, last⟩ := next.finishSaved
  exact ⟨t, ⟨first, second, back, one, two, freed, jump⟩, pc, done,
    fun a k safe => (last _ _ safe).trans ((more _ _ safe).trans (kept _ _ safe))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
