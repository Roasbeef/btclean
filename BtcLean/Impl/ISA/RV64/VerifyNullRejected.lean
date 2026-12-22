import BtcLean.Impl.ISA.RV64.VerifyBackupRejected
import BtcLean.Impl.ISA.RV64.VerifyNullMismatch
import BtcLean.Impl.ISA.RV64.VerifyNullMainReturn
import BtcLean.Impl.ISA.RV64.VerifyNullUnwind

/-!
  # Returning error 11 above a null signature

  Checked claims:
  * A hash mismatch deletes every allocated buffer and returns false to the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s u v w z out result : State} {sig hash right : List UInt8} {flags : Flags}
  {array fresh : Word}
open KeyHash (VectorHandlerHistory Decided VectorAfterPair)
open Core.SequencePool (headers)
open VerifySequenceFixture (kept)
open Tokenizer (Keeps)

/-- The actual saved and active stack releases precede the checked
RET with the original caller restored, verdict zero and script error 11. -/
def NullRejected (flags : Flags) (right : List UInt8) (array : Word)
    (out result : State) : Prop :=
  ∃ start back, NullUnwind flags right out start ∧
    StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4
      [(payload 1, right)] start back ∧
    Returns permissions back (fun w => w = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 ∧
    Keeps live out.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For either P2SH selector a mismatch returns false with error 11,
after releasing the saved and active items and restoring the caller. -/
theorem NullMismatch.finish (failure : NullMismatch flags hash right s v out)
    (run : Decided hash [] right 0 (payload 1) array u v)
    (pair : VectorAfterPair hash [] right 0 (payload 1) array u (lockingFrame flags s w))
    (origin : VectorHandlerHistory sig hash [] right 0 (payload 1) array fresh z)
    (kb : right.length ≤ 520)
    (size : hash.length = 20) (different : Hash160.hash160 right ≠ hash) :
    ∃ result, NullRejected flags right array out result := by
  have arr := (origin.reuse (by decide) kb).1
  subst array
  obtain ⟨_, pc, no, caller, restore, image, status, written⟩ := failure
  obtain ⟨env, start, path, entry, leave, mem⟩ := caller.unwind pc no restore image size
  have empty := run.nullHeader written different
  have err : Span live 0x4000 4 := kept (by decide)
  have stack : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have head : Core.Output.Header out.mem (sp + 56) (headers 4)
      (headers 4 + 72) (headers 4 + 96) := by
    rw [written]
    exact (run.vectorHeader pair).after fun i hi => (stack.field i 8 hi).read_store ..
  have original : Eval.Payload.Initial.Entries permissions lockLive out.mem (headers 4) 4
      [(0, []), (payload 1, right)] := by
    rw [written]
    exact run.vectorPrefixWith pair origin (by decide) kb err (away (by decide))
  rw [← mem] at env head empty original
  have view : Eval.Payload.Initial.Entries permissions live start.mem (headers 4) 4
      [(0, []), (payload 1, right)] := by
    obtain ⟨items, owned, slots⟩ := original
    exact ⟨items, owned.restrict moreLive,
      StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩
  obtain ⟨back, drop, before, result, trace, ret, step, link, restore, no, same⟩ :=
    finishNullMismatch env entry leave head empty view
  rw [mem] at same
  refine ⟨result, start, back, path, drop, ⟨before, result, trace, ret, step, rfl⟩,
    link, restore, no, ?_, same⟩
  rw [same.read err]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
