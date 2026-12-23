import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCleanup
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyLock
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySavedTail

/-!
  # Releasing the saved RV64 signature and null key

  Checked claims:
  * Only a nonempty signature needs a saved payload delete.
  * Both paths delete the 48-byte array and retain the caller's verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Verify

set_option maxRecDepth 65536

variable {s t : State} {r : Nat → Word} {xs : List UInt8} {verdict : Word}

/-- Only a nonempty signature is deleted before the saved array. -/
def SavedZeroKeyDeleted (xs : List UInt8) (s t : State) : Prop :=
  ∃ a, (if xs = [] then a = s else
    ViaDelete permissions live zeroKeyReply coreRV64VerifyScriptBase sp 402
      (buffer backup) (word xs.length) s a) ∧
    ViaDelete permissions live zeroKeyReply coreRV64VerifyScriptBase sp 424 backup 48 a t

/-- The null key has no payload. The verifier releases the signature
when present and the array in both cases, leaving memory intact. -/
theorem ZeroKeyBackup.release (copy : ZeroKeyBackup s.mem xs)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 380)
    (state : Cursors r sp 0x6028 verdict backup (backup + 48) 48 s.regs) :
    ∃ t, SavedZeroKeyDeleted xs s t ∧ t.pc = coreRV64VerifyScriptBase + 424 ∧
      Leaving r sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  have read : Span permissions.readable backup 48 := copy.slots.1.2.1
  obtain ⟨loc, rs, m⟩ := s
  dsimp only at pc copy env state
  subst loc
  have start : Span permissions.readable backup 24 := by
    simpa using read.field 0 24 (by decide)
  have second : DataAccess permissions.readable (backup + 24) 8 :=
    ⟨by decide, read.field 24 8 (by decide)⟩
  have first : Output.Header m backup (signaturePtr (buffer backup) xs)
      (signaturePtr (buffer backup) xs + word xs.length)
      (signaturePtr (buffer backup) xs + word xs.length) := copy.entries.head.1
  have last : readLE m (backup + 24) 8 = 0 := copy.entries.tail.head.1.1
  by_cases empty : xs = []
  · subst xs
    obtain ⟨c, tail, array, leave⟩ :=
      dropSavedBothNull env.code.1 state (by decide)
        ⟨by decide, by simpa using read.field 0 8 (by decide)⟩ first.1 second last env.code.2.1
    have done := resumeZeroKeyDelete env tail array leave.1 (by decide)
    exact ⟨_, ⟨_, by simp, done⟩, rfl, leave, rfl⟩
  rw [signaturePtr, ite_eq_right empty] at first
  obtain ⟨a, path, args, cur, item⟩ :=
    dropSavedFirst env.code.1 state (by decide) start (by decide) first.1 first.2.2
      (by decide) env.code.2.1
  have one := resumeZeroKeyDelete env path args cur.1.1 (by decide)
  obtain ⟨c, tail, array, leave⟩ :=
    dropSavedLastNull env.code.1 cur item (by decide) second last env.code.2.1
  have two := resumeZeroKeyDelete env tail array leave.1 (by decide)
  exact ⟨_, ⟨_, by rw [ite_eq_right empty]; exact one, two⟩, rfl, leave, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
