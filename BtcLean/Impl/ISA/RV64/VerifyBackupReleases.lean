import BtcLean.Impl.ISA.RV64.VerifyBackupOwned
import BtcLean.Impl.ISA.RV64.VerifySavedDestroy

/-!
  # Releasing the two saved RV64 P2PKH inputs

  The P2SH selector causes the verifier to keep a second vector during
  the locking script. The destructor visits its slots in order before
  releasing the array. Both payload calls resume at the same address.

  Checked claims:
  * The first request names the saved signature and the next names the saved key.
  * The last request releases the 48-byte array and resumes the main destructor.
  * Each checked request has a reply preserving the verdict and memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

variable {r : Nat → Word} {verdict link count : Word}

/-- The reached sized delete resumes at the caller's link without
changing the registers or memory in this sequence fixture. -/
theorem resumeDelete
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (path : CheckedTrace permissions s call)
    (args : DeleteAt coreRV64VerifyScriptBase link ptr count s.mem call)
    (top : call.regs 2 = sp) (nz : ptr ≠ 0) :
    ViaDelete permissions live respond coreRV64VerifyScriptBase sp link ptr count s
      ⟨coreRV64VerifyScriptBase + link, call.regs, s.mem⟩ := by
  refine ⟨call, env.request path args top nz, ?_, args.2.1.symm, fun _ _ => rfl, ?_⟩
  · rw [VerifySequencePool.atDelete args.1, args.2.1, args.2.2.2.2]
  intro a _
  exact congrFun args.2.2.2.2.symm a

/-- The verifier releases each original saved buffer and then the
array. The two payload calls have the same link but distinct arguments. -/
def SavedDeleted (left right : List UInt8) (s t : State) : Prop :=
  ∃ a b, ViaDelete permissions live respond coreRV64VerifyScriptBase sp 402
      (buffer backup) (word left.length) s a ∧
    ViaDelete permissions live respond coreRV64VerifyScriptBase sp 402
      (buffer (backup + 24)) (word right.length) a b ∧
    ViaDelete permissions live respond coreRV64VerifyScriptBase sp 424 backup 48 b t

/-- The three actual releases lead to the main stack destructor with
the caller's verdict, register frame and error memory unchanged. -/
theorem BackupStack.release (copy : BackupStack s.mem left right)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 380)
    (state : Cursors r sp 0x6028 verdict backup (backup + 48) 48 s.regs) :
    ∃ t, SavedDeleted left right s t ∧ t.pc = coreRV64VerifyScriptBase + 424 ∧
      Leaving r sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  have read : Span permissions.readable backup 48 := copy.slots.1.2.1
  obtain ⟨loc, rs, m⟩ := s
  dsimp only at pc copy env state
  subst loc
  have start : Span permissions.readable backup 24 := by
    simpa using read.field 0 24 (by decide)
  have finish : Span permissions.readable (backup + 24) 24 := read.field 24 24 (by decide)
  have first := copy.entries.head.1
  have last := copy.entries.tail.head.1
  obtain ⟨a, path, args, cur, item⟩ :=
    dropSavedFirst env.code.1 state (by decide) start (by decide) first.1 first.2.2
      (by decide) env.code.2.1
  have one := resumeDelete env path args cur.1.1 (by decide)
  obtain ⟨b, step, request, next, slot⟩ :=
    dropSavedNext env.code.1 cur item (by decide) finish (by decide) last.1 last.2.2
      (by decide) env.code.2.1
  have two := resumeDelete env step request next.1.1 (by decide)
  obtain ⟨c, tail, array, leave⟩ :=
    dropSavedArray env.code.1 next slot (by decide) env.code.2.1
  have three := resumeDelete env tail array leave.1 (by decide)
  exact ⟨_, ⟨_, _, one, two, three⟩, rfl, leave, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
