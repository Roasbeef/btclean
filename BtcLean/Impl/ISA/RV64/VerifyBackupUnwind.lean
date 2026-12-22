import BtcLean.Impl.ISA.RV64.VerifyBackupMismatch
import BtcLean.Impl.ISA.RV64.VerifyBackupReleases

/-!
  # RV64 VerifyScript cleanup on a mismatching P2PKH commitment

  On return from the locking call, the P2SH selector still distinguishes
  the populated backup from the null saved vector. Only the former
  requires calls to sized delete before the main stack destructor.

  Checked claims:
  * A mismatch starts cleanup with the caller's actual saved bounds.
  * Each selector reaches the main destructor with zero verdict and unchanged memory.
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

open VerifySequenceFixture (imageIndex readable)

/-- The failure transfer reads the saved header and starts the
appropriate cleanup path for the original P2SH selector. -/
def Unwind (flags : Flags) (left right : List UInt8) (s t : State) : Prop :=
  ∃ start, CheckedTrace permissions s start ∧
    start.pc = coreRV64VerifyScriptBase + 380 ∧ start.mem = s.mem ∧
    if flags.p2sh then SavedDeleted left right start t else t = start

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A zero return from the locking interpreter leads to active stack
cleanup after releasing the saved stack if it was present. -/
theorem ReturnState.unwind (caller : ReturnState flags left right s out.mem)
    (pc : out.pc = coreRV64VerifyScriptBase + 328) (no : out.regs 10 = 0)
    (restored : GetOp.Restored s.regs out.regs) (image : KeyHash.ImageAt hash out.mem)
    (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    ∃ t, Unwind flags left right out t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 0 t.regs ∧ t.mem = out.mem := by
  have aligned : registers flags 1 &&& ~~~1 = registers flags 1 := by
    change VerifySequenceFixture.regs 1 &&& ~~~1 = VerifySequenceFixture.regs 1
    decide
  obtain ⟨env, truth, test, current⟩ := KeyHash.verifierFrom (q := registers flags)
    ⟨s, caller.call, rfl⟩ ⟨rfl, aligned⟩ caller.outer caller.key restored image size
    (image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))
  refine ⟨env, ?_⟩
  have copy := caller.copy
  unfold SavedPair at copy
  split at copy
  · rename_i enabled
    obtain ⟨first, last, limit⟩ := copy.header
    rw [BitVec.add_assoc] at last limit
    have enter := failedItemWith truth (readable (by decide)) (by decide) current no
      first last limit test
    rw [← pc] at enter
    obtain ⟨a, path, entry, cursors, same⟩ := enter
    rw [← same] at copy env
    obtain ⟨t, via, here, leave, held⟩ :=
      BackupStack.release (s := a) copy env entry cursors
    refine ⟨t, ⟨a, path, entry, same, ?_⟩, .inr here, leave, held.trans same⟩
    rw [ite_eq_left enabled]
    exact via
  rename_i disabled
  have enter := failedItem truth (readable (by decide)) (by decide) current no copy test
  rw [← pc] at enter
  obtain ⟨t, path, entry, ready, same⟩ := enter
  refine ⟨t, ⟨t, path, entry, same, ?_⟩, .inl ⟨entry, ready.2⟩, ready.1, same⟩
  rw [ite_eq_right disabled]

/-- With the saved copy either empty or released, the main destructor
begins with the original caller and the reported zero verdict. -/
theorem Mismatch.unwind (h : Mismatch flags hash left right s v out) (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    ∃ t, Unwind flags left right out t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 0 t.regs ∧ t.mem = out.mem := by
  obtain ⟨_, pc, no, caller, restored, image, _⟩ := h
  exact caller.unwind pc no restored image size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
