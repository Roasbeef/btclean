import BtcLean.Impl.ISA.RV64.VerifyPairExampleInsert

/-!
  # The five sized deletes in the RV64 two-push example

  The old stack allocation is released during growth, before the
  reader is released by the interpreter. The verifier finally
  destroys two one-byte payloads and the two-entry array. Each
  symbol response returns to the supplied link.

  Checked claims:
  * The reached growth and reader requests have the exact replay addresses.
  * The runtime responds to all three final releases without changing memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

variable {s t : State} {ptr dest array address : Word}

/-- The old array is released after moving the first header. Its
24-byte request and link identify this particular delete. -/
theorem growthRelease (s : State) :
    StackCopy.GrowRelease permissions buffers respond coreRV64StackCopyBase 0x5300
      (child sp + -112) 0x5600 0x5000 1 1 s := by
  intro _ _ _ _ _ _ _ call req
  obtain ⟨_, pc, _, _, link, stack, _, ptr, _, size⟩ := req
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [respond, pc, link, stack, ptr, size]
  rfl

/-- The two insertions and second reader result identify both stack
buffers, the reused reader and the replacement array. -/
theorem addresses
    (path : Eval.Payload.ReachedPair permissions live respond coreRV64EvalScriptBase
      0x5300 (child sp) ptr dest array address 1 1 s t) :
    ptr = 0x5800 ∧ dest = 0x5000 ∧ array = 0x9400 ∧ address = 0x9600 := by
  obtain ⟨_, _, _, _, ready, _, ⟨_, _, _, ⟨_, _, ⟨_, header, data⟩, _⟩, _⟩, _⟩ := path
  obtain ⟨_, _, first, buffer⟩ := firstAddresses ready
  obtain ⟨slot, mark⟩ := headerAddress header (.inr rfl)
  exact ⟨first, buffer, slot, dataAddress mark (.inr rfl) data⟩

/-- Both one-byte payloads and the final reader release have the
required runtime responses at their reached call sites. -/
theorem interpreter (s : State) :
    PairHeap permissions live respond coreRV64EvalScriptBase 0x5300 sp 0x3000 0x3005
      first second s := by
  refine ⟨readerRuntime s, initial s, fun h => False.elim (Nat.lt_irrefl 1 h), ?_, ?_⟩
  · intro buf fresh ptr dest _ u path _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := firstAddresses path
    exact ⟨larger u, lastData u, fun h => False.elim (Nat.lt_irrefl 1 h), growthRelease u⟩
  intro ptr dest array address v path _ _ call req
  obtain ⟨_, rfl, _, _⟩ := addresses path
  obtain ⟨_, pc, _, _, link, stack, _, ptr, _, size⟩ := req
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [respond, pc, link, stack, ptr, size]
  rfl

/-- The final calls free both one-byte payloads in push order
and then free the full 48-byte array. -/
theorem releases (s : State) :
    PairReleases permissions live respond coreRV64VerifyScriptBase sp 0x9400 0x5800 0x9600 1 1
      s := by
  refine ⟨fun _ => ?_, fun _ _ _ => ⟨fun _ => ?_, fun _ _ _ _ => ?_⟩⟩
  all_goals
    intro call req
    obtain ⟨_, ⟨pc, link, ptr, size, _⟩, _, _, stack, _⟩ := req
    refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [respond, pc, link, stack, ptr, size]
    rfl

/-- The caller receives the required responses for each actual
allocation and release, independently of the selected verdict. -/
theorem resources :
    PairResources permissions live live fill 0x5300 respond 0 sp 0x6028 0x3000 0x3005
      regs memory first second := by
  intro s _ _
  refine ⟨interpreter s, ?_⟩
  intro ptr dest array address _ _ start path _ _ _
  obtain ⟨rfl, rfl, rfl, rfl⟩ := addresses path
  exact releases start

end BtcLean.Impl.ISA.RV64.VerifyPairExample
