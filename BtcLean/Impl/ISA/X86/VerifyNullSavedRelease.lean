import BtcLean.Impl.ISA.X86.VerifyNullRead
import BtcLean.Impl.ISA.X86.VerifyNullSavedFirst
import BtcLean.Impl.ISA.X86.VerifySavedPairReleaseFrame

/-!
  # Releasing the saved x86-64 stack after OP_0

  The empty signature owns no payload. The key still occupies the
  second slot, and the saved array still spans both headers.

  Checked claims:
  * The key release precedes the 48-byte array release.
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

variable {flags : Script.Flags} {array : Word} {s t u : State}

variable {bound : Word} {yes : Bool}

/-- The checked release path deletes just the second payload and
the two saved headers before reaching the active stack. -/
def SavedNullReleased (key : List UInt8) (s t : State) : Prop :=
  ∃ second back,
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 692
      (buffer true) (word key.length) s second ∧
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp 725 vector 48 second back ∧
    CheckedTrace permissions back t

/-- The saved releases and final jump reach the main destructor
with both main bounds and the selected Boolean unchanged. -/
theorem ReleaseFrame.releaseNull {key : List UInt8}
    (h : ReleaseFrame flags array bound yes s)
    (entry : s.pc = coreAMD64VerifyScriptBase + 645) (start : s.regs 14 = vector)
    (stop : readLE s.mem (sp + 1928#64) 8 = vector + 48)
    (size : readLE s.mem (sp + 1952#64) 8 = 48) (stored : NullStored s.mem key) :
    ∃ t, SavedNullReleased key s t ∧ t.pc = coreAMD64VerifyScriptBase + 750 ∧
      ReleaseFrame flags array bound yes t ∧ Framed s.mem t.mem sp 1968 := by
  have pub := stored.1.tail.head.1
  have run := dropSavedAfterNull (f := s.flags) (fs := s.fsBase) h.env.code.1
    h.env.access h.env.write h.bounds start stop size (readable (by decide))
    (separate (by decide) (by decide) (by decide)) stored.1.head.1.1 pub.1 (by decide)
    pub.2.2 h.env.target h.env.code.2.1
  rw [← entry] at run
  obtain ⟨_, keyCall, edge, args, bp, first, last, result, base, pos, width, limit⟩ := run
  obtain ⟨two, pc, next, more⟩ := h.release edge args (by decide) bp first last result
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
  refine ⟨t, ⟨_, _, two, freed, path⟩, entry, ⟨same.symm ▸ fresh.env,
    tls.trans fresh.tls, regs.symm ▸ fresh.bounds⟩, ?_⟩
  rw [same]
  exact fun a k safe => (last _ _ safe).trans (more _ _ safe)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
