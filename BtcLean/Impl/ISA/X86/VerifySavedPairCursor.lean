import BtcLean.Impl.ISA.X86.VerifySavedPairFrame

/-!
  # The concrete replies for both saved payloads

  The first call releases the signature. The second uses the
  other nonempty push, even when both pushes have the same size.

  Checked claims:
  * Both replies use the actual verifier responder and +692 link.
  * The saved array and both active bounds survive each response.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

/-- The actual return at +692 keeps the saved cursor in R15,
the start in R14 and both bounds in the caller spill area. -/
structure SavedCursor (flags : Script.Flags) (array current : Word) (s : State) : Prop where
  /-- This release belongs to the same verifier. -/
  frame : Unwinding flags array s
  /-- The return enters the saved loop directly. -/
  pc : s.pc = coreAMD64VerifyScriptBase + 692
  /-- The vector start still identifies its two-slot allocation. -/
  start : s.regs 14 = vector
  /-- The cursor identifies the item just released. -/
  slot : s.regs 15 = current
  /-- The size spill holds the complete 48-byte array allocation. -/
  size : readLE s.mem (sp + 1952#64) 8 = 48
  /-- The end pointer follows both saved elements. -/
  stop : readLE s.mem (sp + 1960#64) 8 = vector + 48

/-- The first saved request deletes the signature copy using its
actual capacity, and leaves the loop on the signature's header. -/
theorem Unwinding.firstSaved {signature : List UInt8}
    (h : Unwinding flags array s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48)
    (slot : Core.Output.Holds s.mem vector (buffer false)
      (buffer false + word signature.length) signature) :
    ∃ t, ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer false) (word signature.length) s t ∧
      SavedCursor flags array vector t ∧ Framed s.mem t.mem sp 1968 := by
  have run := dropSavedFirst (f := s.flags) (fs := s.fsBase) h.env.code.1
    h.env.access h.env.write h.bounds start (by decide) stop size (readable (by decide))
    (separate (by decide) (by decide) (by decide)) slot.1.1 (by decide) slot.1.2.2
    h.env.target h.env.code.2.1
  rw [← entry] at run
  obtain ⟨_, call, edge, args, bp, first, last, no, base, pos, width, limit⟩ := run
  obtain ⟨via, pc, fresh, keep⟩ := h.release edge args (by decide) bp first last no
  have regs := (resume_abi live call 0).2.2.2.1
  exact ⟨resume call 0, via, ⟨fresh, pc, (regs 14 (by decide)).trans base,
    (regs 15 (by decide)).trans pos, width, limit⟩, keep⟩

/-- Advancing the cursor reaches the public key's own saved slot
and releases its exact payload with the same +692 link. -/
theorem SavedCursor.secondSaved {key : List UInt8}
    (h : SavedCursor flags array vector s)
    (slot : Core.Output.Header s.mem (vector + 24) (buffer true)
      (buffer true + word key.length) (buffer true + word key.length)) :
    ∃ t, ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer true) (word key.length) s t ∧
      SavedCursor flags array (vector + 24) t ∧ Framed s.mem t.mem sp 1968 := by
  have env := h.frame.env
  have run := dropSavedSecond (f := s.flags) (fs := s.fsBase) env.code.1
    env.access env.write h.frame.bounds h.start h.slot (by decide)
      h.stop h.size (readable (by decide))
    slot.1 (by decide) slot.2.2 env.target env.code.2.1
  rw [← h.pc] at run
  obtain ⟨_, call, edge, args, bp, first, last, no, base, pos, width, limit⟩ := run
  obtain ⟨via, pc, fresh, keep⟩ := h.frame.release edge args (by decide) bp first last no
  have regs := (resume_abi live call 0).2.2.2.1
  exact ⟨resume call 0, via, ⟨fresh, pc, (regs 14 (by decide)).trans base,
    (regs 15 (by decide)).trans pos, width, limit⟩, keep⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
