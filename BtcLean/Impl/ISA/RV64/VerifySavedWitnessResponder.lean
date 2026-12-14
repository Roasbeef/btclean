import BtcLean.Impl.ISA.RV64.VerifyResponder
import BtcLean.Impl.ISA.RV64.VerifySavedEmpty

/-!
  # RV64 Core runtime for the saved OP_1 fixture

  Extend the two-allocation responder with the two requests for the
  P2SH copy. The four results occupy different addresses. The actual
  size, link and stack pointer identify each request.

  Checked claims:
  * The original zero fills and allocations still receive their responses.
  * The saved vector and byte are fresh throughout the reached calls.
  * All four sized delete calls preserve the caller and resume at the
    matching links.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySavedWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval)
open BtcLean.Impl.ISA.RV64.Verify
open VerifyWitness (permissions sp low fill live allocate readable)
open Eval.Numeric (owned ViaNew Both Allocations)

set_option maxRecDepth 16384

/-- The runtime supplies the two deep-copy allocations and their
sized deletes in addition to the original OP_1 responses. -/
def respond (s : State) : Option State :=
  VerifyWitness.respond s <|>
    if s.pc = coreRV64OperatorNewBase ∧ s.regs 2 = sp then
      if s.regs 1 = coreRV64VerifyScriptBase + 748 ∧ s.regs 10 = 24 then
        some (allocate s 0x5700)
      else if s.regs 1 = coreRV64VerifyScriptBase + 772 ∧ s.regs 10 = 1 then
        some (allocate s 0x5800)
      else none
    else if s.pc = coreRV64SizedDeleteBase ∧ s.regs 2 = sp ∧
        ((s.regs 1 = coreRV64VerifyScriptBase + 402 ∧ s.regs 10 = 0x5800 ∧ s.regs 11 = 1) ∨
         (s.regs 1 = coreRV64VerifyScriptBase + 424 ∧ s.regs 10 = 0x5700 ∧ s.regs 11 = 24)) then
      some ⟨s.regs 1, s.regs, s.mem⟩
    else none

/-- Both pairs of verified zero fills use the original bounded store. -/
theorem fills : Memset.Runtime permissions fill respond := by
  intro s req
  obtain ⟨t, answer, rest⟩ := VerifyWitness.fills s req
  refine ⟨t, ?_, rest⟩
  rw [respond, answer]
  rfl

variable {s t : State} {buf fresh dst ptr : Word}

private theorem resumes (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (allocate s ptr) := by
  refine ⟨rfl, ?_, fun _ _ => rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp [allocate, put, show j ≠ 10 by omega]

private theorem numberReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64ScriptNumBase + 192) (top : s.regs 2 = low)
    (size : s.regs 10 = 1) : respond s = some (allocate s 0x5500) := by
  rw [respond, VerifyWitness.respond, pc, link, top, size]
  rfl

private theorem moveReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64StackMoveBase + 314) (top : s.regs 2 = low + 32)
    (size : s.regs 10 = 24) : respond s = some (allocate s 0x5600) := by
  rw [respond, VerifyWitness.respond, pc, link, top, size]
  rfl

/-- The actual allocation from the serializer returns the first address. -/
theorem payloadPtr (path : ViaNew permissions live respond
    (coreRV64EvalScriptBase + 1318 + 0x20f198) (coreRV64EvalScriptBase + 1318 + -0x732 + 192)
    low 1 buf s t) : buf = 0x5500 := by
  obtain ⟨call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [numberReply pc link top size] at reply
  cases reply
  exact result.symm

/-- The allocator admits both reached requests and protects the
previously allocated payload during vector insertion. -/
theorem allocations (s : State) :
    Allocations permissions live respond coreRV64EvalScriptBase low s := by
  constructor
  · intro call _ pc _ _ top _ link size
    exact ⟨_, numberReply pc link top size, resumes _ _ _, VerifyWitness.payload⟩
  intro buf t path _ _ _ _ _ _ call _ pc _ _ top _ link size
  rw [payloadPtr path]
  exact ⟨_, moveReply pc link top size, resumes _ _ _, VerifyWitness.vector⟩

/-- The two checked allocation calls force the exact payload and vector addresses. -/
theorem pointers (path : Both permissions live respond (coreRV64EvalScriptBase + 1318)
    low buf fresh s t) : buf = 0x5500 ∧ fresh = 0x5600 := by
  obtain ⟨mid, number, call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [moveReply pc link top size] at reply
  cases reply
  exact ⟨payloadPtr number, result.symm⟩

/-- The saved vector misses both source allocations. -/
theorem vector : StackMove.Allocation (sourceLive live 0x5500 0x5600) permissions 0x5700 := by
  refine ⟨⟨by decide, readable (by decide), interval (by decide) ?_⟩,
    interval (by decide) ?_, by decide, by decide, fun _ hi => by omega⟩
  · intro x lo hi
    have start : 0x5700 ≤ x.toNat := lo
    have stop : x.toNat < 0x5718 := hi
    unfold sourceLive withElement owned live
    rintro ((h | rfl) | h)
    · omega
    · exact (by decide : ¬0x5700 ≤ (0x5500 : Word).toNat) start
    · rw [BitVec.toNat_sub_of_le (show (0x5600 : Word) ≤ x from by
        rw [BitVec.le_def]
        exact le_trans (by decide) start)] at h
      change x.toNat - 0x5600 < 24 at h
      omega
  · intro x lo hi
    exact .inr (.inl ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)

/-- The copied byte is fresh after all three preceding allocations. -/
theorem payload :
    Number.Allocation (vectorLive live 0x5500 0x5600 0x5700) permissions 0x5800 := by
  refine ⟨⟨by decide, readable (by decide), interval (by decide) ?_⟩,
    interval (by decide) ?_, by decide, by decide, fun _ hi => by omega⟩
  · intro x lo hi
    have eq : x = 0x5800 := BitVec.eq_of_toNat_eq (by omega)
    subst x
    unfold vectorLive sourceLive withElement owned live
    decide
  · intro x lo hi
    exact .inr (.inl ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)

private theorem copyReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 748) (top : s.regs 2 = sp)
    (size : s.regs 10 = 24) : respond s = some (allocate s 0x5700) := by
  rw [respond, VerifyWitness.respond, pc, link, top, size]
  rfl

private theorem byteReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 772) (top : s.regs 2 = sp)
    (size : s.regs 10 = 1) : respond s = some (allocate s 0x5800) := by
  rw [respond, VerifyWitness.respond, pc, link, top, size]
  rfl

/-- The third allocation returns the saved vector address. -/
theorem savedPtr (path : ViaNew permissions (betweenCalls (sourceLive live buf fresh) sp)
    respond coreRV64OperatorNewBase (coreRV64VerifyScriptBase + 748) sp 24 dst s t) :
    dst = 0x5700 := by
  obtain ⟨call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [copyReply pc link top size] at reply
  cases reply
  exact result.symm

/-- The fourth allocation returns the saved payload address. -/
theorem copiedPtr (path : ViaNew permissions (betweenCalls (vectorLive live buf fresh dst) sp)
    respond coreRV64OperatorNewBase (coreRV64VerifyScriptBase + 772) sp 1 ptr s t) :
    ptr = 0x5800 := by
  obtain ⟨call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [byteReply pc link top size] at reply
  cases reply
  exact result.symm

/-- The vector-copy request receives the fresh saved vector. -/
theorem copy (r : Nat → Word) (m : Memory) :
    CopyVectorRuntime permissions live respond 0 fill sp low r m := by
  intro s t buf fresh call _ path _ _ _ pc _ _ top _ link size
  obtain ⟨rfl, rfl⟩ := pointers path
  exact ⟨_, copyReply pc link top size, resumes _ _ _, vector⟩

/-- The copy's payload request receives the fresh fourth allocation. -/
theorem byte (r : Nat → Word) (m : Memory) :
    CopyByteRuntime permissions live respond 0 fill sp low r m := by
  intro s t buf fresh dst call _ path _ _ saved _ pc _ _ top _ link size
  obtain ⟨rfl, rfl⟩ := pointers path
  rw [savedPtr saved]
  exact ⟨_, byteReply pc link top size, resumes _ _ _, payload⟩

/-- The four sized deletes release the saved payload and vector
first and the original payload and vector next. -/
theorem deletes (r : Nat → Word) (m : Memory) :
    ReleaseBothInput permissions live live fill respond 0 sp low r m := by
  intro s t u v w start buf fresh dst ptr _ path _ _ saved _ copied _ _ _ _
  obtain ⟨rfl, rfl⟩ := pointers path
  rw [savedPtr saved, copiedPtr copied]
  refine ⟨⟨?_, ?_⟩, fun _ _ _ _ _ => ⟨?_, ?_⟩⟩
  all_goals
    first | intro mid _ _ call req | intro call req
    obtain ⟨_, ⟨pc, link, ptr, size, _⟩, _, _, top, _⟩ := req
    refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [respond, VerifyWitness.respond, pc, link, top, ptr, size]
    rfl

end BtcLean.Impl.ISA.RV64.VerifySavedWitness
