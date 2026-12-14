import BtcLean.Impl.ISA.RV64.VerifySequenceExampleRuntime
import BtcLean.Impl.ISA.Spend.SequenceAgreement

/-!
  # A complete RV64 entry for the general sequence verifier

  The reached reader and both allocations determine which
  addresses the verifier must release. The responder checks
  their exact sizes and the two verifier return links.

  Checked claims:
  * The two payloads and replacement array have concrete deletes.
  * The original fixture supplies the general verifier entry.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifyPairExample
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 65536

/-- The occupied slots contain the two original bytes in script order. -/
def values : StackItems.Items := [(0x5800, [0]), (0x9600, [1])]

/-- The verifier may delete both one-byte allocations in push order
and then release the entire 48-byte header array. -/
theorem stackReleases (s : State) :
    StackReleases permissions live respond coreRV64VerifyScriptBase sp 0x9400 2 values s := by
  refine ⟨fun _ => ?_, fun _ _ _ => ⟨fun _ => ?_, fun _ _ _ _ => ?_⟩⟩
  all_goals
    intro call req
    obtain ⟨_, ⟨pc, link, ptr, size, _⟩, _, _, stack, _⟩ := req
    refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [respond, pc, link, stack, ptr, size]
    rfl

/-- The original allocator and sized deletes meet all reached
requests of the general verifier for this program. -/
theorem sequenceRuntime :
    SequenceResources permissions live live fill 0x5300 respond 0 sp 0x6028 regs memory
      PushExample.tokens := by
  intro s _ _
  refine ⟨runtime s, ?_⟩
  intro array count items back start run order _ _
  obtain ⟨_, _, _, path, _⟩ := run
  obtain ⟨rfl, rfl, rfl, _, _⟩ := two path order
  exact stackReleases start

/-- The five locking bytes and concrete machine state supply every
entry condition of the general verifier on RV64. -/
theorem entry :
    SequenceEntry permissions live live respond memory regs 0 sp low fill 0x5300 PushExample.bytes
      PushExample.tokens PositiveExample.flags
      (PositiveExample.tx.inputWitness PositiveExample.index) := by
  refine ⟨0x6028, 0xc0ffee, 0x3000, 0x3005, loaded, frames, environment, fills, ready, rfl,
    by decide, by decide, by decide, unlocking, locking, rfl, away (by decide),
    away (by decide), readable (by decide), kept (by decide), kept (by decide),
    kept (by decide +kernel), kept (by decide +kernel), copy, suffix, tables, ?_,
    sequenceRuntime⟩
  intro token member
  change token ∈ [first, second] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact (noBulk respond).2

end BtcLean.Impl.ISA.RV64.VerifySequenceExample
