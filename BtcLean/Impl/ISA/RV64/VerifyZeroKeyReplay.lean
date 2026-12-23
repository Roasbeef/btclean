import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPool

/-!
  # Replaying earlier RV64 services under the digest allocator

  Each transfer retains the original call and return states. This
  leaves the checked instructions and every ABI obligation unchanged.

  Checked claims:
  * Allocations outside the digest link give the same pointers and memory.
  * Both verifier fills and every memmove keep their original responses.
  * The growth helper uses the same allocation and release for null vectors.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open VerifySequencePool (permissions respond)
open VerifyWitness (fill)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {live : Word → Prop} {s t : State} {sp ptr link entry size old dest : Word}
  {n : Nat} {response : State → Option State}

/-- An allocation away from the digest site retains the original
request and response at the same reached states. -/
theorem replayNew (path : ViaNew permissions live response entry link sp size ptr s t)
    (away : link ≠ coreRV64EvalScriptBase + 1912)
    (sub : ∀ a b, response a = some b → backupReply a = some b) :
    ViaNew permissions live zeroKeyReply entry link sp size ptr s t := by
  obtain ⟨call, back, trace, pc, text, ex, top, ra, arg, reply, rest⟩ := path
  refine ⟨call, back, trace, pc, text, ex, top, ra, arg, ?_, rest⟩
  rw [zeroKeyReply_other (fun h => away (ra.symm.trans h.2.1))]
  exact sub call back reply

/-- A bulk copy uses the same memmove response and destination. -/
theorem replayMove (path : Memmove.Via permissions live response 0x5300 link sp old dest n s t)
    (sub : ∀ a b, response a = some b → backupReply a = some b) :
    Memmove.Via permissions live zeroKeyReply 0x5300 link sp old dest n s t := by
  obtain ⟨call, trace, request, ra, top, dst, src, reply, rest⟩ := path
  refine ⟨call, trace, request, ra, top, dst, src, ?_, rest⟩
  have other : call.pc ≠ coreRV64OperatorNewBase := by rw [request.1]; decide
  rw [zeroKeyReply_other (fun h => other h.1)]
  exact sub call t reply

/-- Every reached verifier fill returns the original bytes. -/
theorem replayFills {buffers : List Word}
    (path : Memset.Via permissions fill respond buffers s t) :
    Memset.Via permissions fill zeroKeyReply buffers s t := by
  induction buffers generalizing s with
  | nil => exact path
  | cons d ds ih =>
    rw [Memset.Via] at path ⊢
    obtain ⟨entry, back, trace, request, dst, reply, filled, tail⟩ := path
    exact ⟨entry, back, trace, request, dst,
      zeroKeyReply_of_pc (by rw [request.1]; decide) reply, filled, ih tail⟩

/-- Inserting a null vector changes no allocation or release on
the path through the actual stack growth helper. -/
theorem replayNullGrowth
    (path : StackCopy.NullGrowth permissions live respond (coreRV64EvalScriptBase + -0x4b752)
      sp old dest n s t) :
    StackCopy.NullGrowth permissions live zeroKeyReply (coreRV64EvalScriptBase + -0x4b752)
      sp old dest n s t := by
  obtain ⟨moved, back, last, ⟨first, alloc, trace, pc⟩,
    ⟨call, req, reply, abi⟩, endRun⟩ := path
  exact ⟨moved, back, last,
    ⟨first, replayNew alloc (by decide) (fun _ _ h => reply_kept h), trace, pc⟩,
    ⟨call, req, zeroKeyReply_of_pc (by rw [req.2.1]; decide) reply, abi⟩, endRun⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
