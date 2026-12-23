import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReturnState
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySavedCursors

/-!
  # Returning from the RV64 interpreter with an empty key

  Core loads the actual saved bounds on a zero interpreter result, then
  runs the saved destructor using precisely those bounds.

  Checked claims:
  * The caller and image supply the code, registers and memory used by cleanup.
  * At entry to the main destructor the verdict is zero and memory is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t out : State} {hash bytes : List UInt8} {flags : Flags}

open VerifySequenceFixture (live imageIndex readable)

/-- Core reads the saved bounds before dropping the saved stack if present. -/
def ZeroKeyUnwind (flags : Flags) (bytes : List UInt8) (s t : State) : Prop :=
  ∃ start, CheckedTrace permissions s start ∧
    start.pc = coreRV64VerifyScriptBase + 380 ∧ start.mem = s.mem ∧
    DropSavedZeroKey flags bytes start t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the interpreter restores its caller the verifier can test
the return value and later run the linked cleanup and epilogue. -/
theorem ZeroKeyReturnState.verifier (caller : ZeroKeyReturnState flags bytes s out.mem)
    (restored : GetOp.Restored s.regs out.regs) (image : KeyHash.ImageAt hash out.mem)
    (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    Text.Mapped coreRV64VerifyScriptBase truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase truthCode.size ∧
    Live (registers flags) sp 0x6028 out.regs := by
  have aligned : registers flags 1 &&& ~~~1 = registers flags 1 := by
    change VerifySequenceFixture.regs 1 &&& ~~~1 = VerifySequenceFixture.regs 1
    decide
  exact KeyHash.verifierFrom (q := registers flags)
    ⟨s, caller.call, rfl⟩ ⟨rfl, aligned⟩ caller.outer caller.key restored image size
    (image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))

/-- A zero interpreter result reaches the main destructor with the
original error word, after any saved signature when present and array have been released. -/
theorem ZeroKeyReturnState.unwind (caller : ZeroKeyReturnState flags bytes s out.mem)
    (pc : out.pc = coreRV64VerifyScriptBase + 328) (no : out.regs 10 = 0)
    (restored : GetOp.Restored s.regs out.regs) (image : KeyHash.ImageAt hash out.mem)
    (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    ∃ t, ZeroKeyUnwind flags bytes out t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 0 t.regs ∧ t.mem = out.mem := by
  obtain ⟨env, truth, test, current⟩ := caller.verifier restored image size
  refine ⟨env, ?_⟩
  have copy := caller.copy
  obtain ⟨first, last, limit⟩ := copy.bounds
  have enter := failedItemWith truth (readable (by decide)) (by decide) current no
    first last limit test
  rw [← pc] at enter
  obtain ⟨a, path, entry, cursors, same⟩ := enter
  have ready : AtRelease flags 0 a := ⟨entry, cursors⟩
  rw [← same] at copy env
  obtain ⟨t, drop, here, leave, held⟩ := ready.dropZeroKey copy env
  exact ⟨t, ⟨a, path, entry, same, drop⟩, here, leave, held.trans same⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
