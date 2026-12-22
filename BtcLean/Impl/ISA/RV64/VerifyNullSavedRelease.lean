import BtcLean.Impl.ISA.RV64.VerifyBackupReleases
import BtcLean.Impl.ISA.RV64.VerifyNullLock
import BtcLean.Impl.ISA.RV64.VerifyNullSavedFirst

/-!
  # Releasing the saved RV64 key after OP_0

  The first slot needs no allocation. The checked path passes directly
  through that header to the saved key, then releases the two-slot array.

  Checked claims:
  * The only payload request names the key stored in the second slot.
  * The 48-byte array release resumes at the main stack destructor.
  * Both replies preserve the verdict, caller frame and memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify

set_option maxRecDepth 65536

variable {s t : State} {r : Nat → Word} {key : List UInt8} {verdict : Word}

/-- The saved vector releases its key and then its full array. -/
def SavedNullDeleted (key : List UInt8) (s t : State) : Prop :=
  ∃ a, ViaDelete permissions live respond coreRV64VerifyScriptBase sp 402
      (buffer (backup + 24)) (word key.length) s a ∧
    ViaDelete permissions live respond coreRV64VerifyScriptBase sp 424 backup 48 a t

/-- The null signature skips the first delete. Core releases the key
and array before returning to the main destructor with memory intact. -/
theorem NullBackup.release (copy : NullBackup s.mem key)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 380)
    (state : Cursors r sp 0x6028 verdict backup (backup + 48) 48 s.regs) :
    ∃ t, SavedNullDeleted key s t ∧ t.pc = coreRV64VerifyScriptBase + 424 ∧
      Leaving r sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  have read : Span permissions.readable backup 48 := copy.slots.1.2.1
  obtain ⟨loc, rs, m⟩ := s
  dsimp only at pc copy env state
  subst loc
  have start : DataAccess permissions.readable backup 8 :=
    ⟨by decide, by simpa using read.field 0 8 (by decide)⟩
  have finish : Span permissions.readable (backup + 24) 24 := read.field 24 24 (by decide)
  have last := copy.entries.tail.head.1
  obtain ⟨b, step, request, next, slot⟩ :=
    dropSavedAfterNull env.code.1 state (by decide) (by decide) start copy.entries.head.1.1
      finish (by decide) last.1 last.2.2 (by decide) env.code.2.1
  have one := resumeDelete env step request next.1.1 (by decide)
  obtain ⟨c, tail, array, leave⟩ :=
    dropSavedArray env.code.1 next slot (by decide) env.code.2.1
  have two := resumeDelete env tail array leave.1 (by decide)
  exact ⟨_, ⟨_, one, two⟩, rfl, leave, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
