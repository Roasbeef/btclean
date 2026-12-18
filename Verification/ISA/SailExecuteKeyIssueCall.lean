import SailExecuteKeyRouteWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessSigContinue

/-!
  # The paired errors.As invocation

  The returned allocation is the destination. The source error
  words are loaded from their two saved slots before the jump
  through the classifier trampoline.

  Checked claims:
  * The checked and paired calls supply the same original error
      and zeroed destination to the classifier.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live Segment separate low)
open PushFixture (ram below)
open EngineWitness.KeyHash (checkSigSP parseIssue verifierData RouteCode IssueCall issueExternal
  issueCaller FreshIssue ClassifyCall)
open Execute (callErrorsAs)

set_option maxRecDepth 65536

variable {scratch m : Memory} {r v z : State}

/-- From the exact allocation response both models reach the classifier
with the saved interface and a fresh 24-byte target. -/
theorem classifyCall (fresh : FreshIssue scratch r v)
    (call : IssueCall z r) (code : RouteCode r.mem)
    (tag : readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase)
    (obj : readLE r.mem (checkSigSP + 728) 8 = btcdRV64ECDSAParseErrorBase)
    (guard : readLE r.mem (0x6000 + 16) 8 = 0x7000)
    (data : Segment.Installed m verifierData)
    (kept : Core.Heap.Preserved live old 296 m r.mem) :
    ∃ q, ClassifyCall v q ∧ Relation.ReflTransGen (PairedIn ram RouteImages) v q := by
  obtain ⟨_, link, sp, g, _⟩ := call.1
  obtain ⟨exit, top, thread, hold⟩ := fresh.caller
  have next := code.after (issueExternal hold)
  obtain ⟨q, trace, pc, ret, stack, gp, src, ptr, typ, dst, mem⟩ :=
    callErrorsAs (p := routePolicy) next.handler.1 (member_access .handler next.handler.2.1)
      next.classJump.1 (member_access .classify next.classJump.2.1)
      (below (by decide)) (by decide) (top.trans sp)
  rw [← link, ← exit] at trace
  have goroutine := gp.trans (thread.trans g)
  obtain ⟨checked, paired⟩ := routeStep next trace (by rw [pc]; decide)
  refine ⟨q, ⟨checked, mem, ⟨pc, ret, stack, goroutine⟩,
    ⟨src.trans ?_, ptr.trans ?_, typ, dst.trans fresh.ptr⟩, ⟨dst, ?_⟩, ?_, ?_,
      mem.symm ▸ next⟩, paired⟩
  · exact (hold.read (issueCaller (by decide) (by decide))).trans tag
  · exact (hold.read (issueCaller (by decide) (by decide))).trans obj
  · rw [mem, dst]
    exact fresh.zero
  · rw [mem]
    exact parseIssue data (kept.trans (issueExternal hold))
  rw [mem, goroutine]
  exact (issueExternal hold _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans guard

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.classifyCall

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
