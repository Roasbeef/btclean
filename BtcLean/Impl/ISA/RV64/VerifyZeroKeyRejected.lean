import BtcLean.Impl.ISA.RV64.VerifyBackupRejected
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyMismatch
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPopStack
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyMainReturn
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyUnwind

/-!
  # Returning error 11 above a null key

  Checked claims:
  * A hash mismatch deletes every allocated buffer and returns false to the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s u v w z out result : State} {sig hash right : List UInt8} {flags : Flags}
open KeyHash (EmptyHistory Decided VectorAfterPair)
open Core.SequencePool (headers)
open VerifySequenceFixture (kept)
open Tokenizer (Keeps)

/-- The actual saved and active stack releases precede the checked
RET with the original caller restored, verdict zero and script error 11. -/
def ZeroKeyRejected (flags : Flags) (right : List UInt8)
    (out result : State) : Prop :=
  ∃ start back, ZeroKeyUnwind flags right out start ∧
    StackDeleted permissions live zeroKeyReply coreRV64VerifyScriptBase sp (headers 4) 4
      (zeroKeyBuffers right) start back ∧
    Returns permissions back (fun w => w = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 ∧
    Keeps live out.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For either P2SH selector a mismatch returns false with error 11,
after releasing the saved and active items and restoring the caller. -/
theorem ZeroKeyMismatch.finish (failure : ZeroKeyMismatch flags hash right s v out)
    (run : Decided hash right [] (firstPtr right) 0 (headers 4) u v)
    (pair : VectorAfterPair hash right [] (firstPtr right) 0 (headers 4) u (lockingFrame flags s w))
    (origin : EmptyHistory sig hash right [] (firstPtr right) 0 (headers 4) 0 z)
    (kb : right.length ≤ 520)
    (size : hash.length = 20) (different : Hash160.hash160 [] ≠ hash) :
    ∃ result, ZeroKeyRejected flags right out result := by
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
      [(firstPtr right, right), (0, [])] := by
    rw [written]
    exact run.emptyPrefixWith pair origin kb (by decide) err (away (by decide))
  rw [← mem] at env head empty original
  have view : Eval.Payload.Initial.Entries permissions live start.mem (headers 4) 4
      [(firstPtr right, right), (0, [])] := by
    obtain ⟨items, owned, slots⟩ := original
    exact ⟨items, owned.restrict moreLive,
      StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩
  obtain ⟨back, drop, before, result, trace, ret, step, link, restore, no, same⟩ :=
    finishZeroKeyMismatch env entry leave head empty view
  rw [mem] at same
  refine ⟨result, start, back, path, drop, ⟨before, result, trace, ret, step, rfl⟩,
    link, restore, no, ?_, same⟩
  rw [same.read err]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
