import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueRequest

/-!
  # Allocation at the RV64 CHECKSIG result slot

  The stack has room for one header. Only the single payload byte
  needs a new allocation. Its address is outside the retained items
  and the linked image is still present when the allocator runs.

  Checked claims:
  * The caller reaches operator new with the decoded link and aligned stack.
  * The scoped response preserves the caller and returns fresh storage.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]
variable {keep : Word → Prop}

variable [room : StackRoom (BitVec 64)]

/-- The allocation separates two checked traces. The operator runs
at a loaded entry and may reuse only a fresh one-byte region. -/
def ResultAllocation (keep : Word → Prop) (s t : State) : Prop :=
  (∃ call, CheckedTrace permissions s call ∧ call.pc = coreRV64OperatorNewBase ∧
    Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
    TextAccess permissions call.pc coreRV64OperatorNew.size ∧
    call.regs 1 = coreRV64EvalScriptBase + 7526 ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = 1 ∧
    respond call = some t ∧ GetOp.Resumes keep call t ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 1 ∧
    t = VerifyWitness.allocate call (payload 2)) ∧
  t.pc = coreRV64EvalScriptBase + 7526 ∧ t.regs 10 = payload 2 ∧
  t.regs 25 = headers room.slots ∧ t.regs 26 = booleanVector true ∧
  DepthRegs s.regs t.regs ∧ t.mem = clearResultSlot s.mem true

/-- The result slot is cleared, the checked call requests one byte
and the scoped allocator resumes at the linked return address. -/
theorem allocateTrueResult
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64EvalScriptBase + 7474)
    (top : s.regs 2 = child sp) (slot : s.regs 25 = headers room.slots)
    (source : s.regs 26 = booleanVector true)
    (space : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ t, ResultAllocation keep s t := by
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, start, loc, len, dst, src, _, saved, cleared⟩ :=
    clearResult mapped ex top slot source (image.boolean size true)
  rw [← pc] at start
  change a.pc = coreRV64EvalScriptBase + 7508 at loc
  have base := (saved.1 2 (by decide)).trans top
  have value : readLE a.mem (child sp + 120) 8 = 1 := by
    rw [cleared, clearResultSlot, readLE_store64]
    rfl
  obtain ⟨call, jump, target, link, request, pos, vec, _, held, mem⟩ :=
    trueResultRequest (start.mapped mapped ex.2) ex base len value
  rw [← loc] at jump
  have path := start.trans jump
  have preserved := saved.trans held
  refine ⟨VerifyWitness.allocate call (payload 2),
    ⟨call, path, target, ?_, ?_, link, (held.1 2 (by decide)).trans base, by decide, request,
      trueResultReply target link request, VerifyPairExample.allocated .., space, rfl⟩,
    link, rfl, pos.trans dst, vec.trans src, ⟨?_, preserved.2⟩, mem.trans cleared⟩
  · rw [target]
    exact (image.trace path).mapped size (imageIndex coreRV64OperatorNewBase) rfl (by decide)
  · rw [target]
    exact executable .allocate (by decide)
  intro j hj
  have ne : j ≠ 10 := by simp at hj; omega
  simpa [VerifyWitness.allocate, put, ne] using preserved.1 j hj

/-- The one-byte allocation leaves all code and linked data available. -/
theorem ResultAllocation.image (alloc : ResultAllocation keep s t)
    (image : ScriptImage script s.mem) :
    ScriptImage script t.mem := by
  obtain ⟨call, trace, _, _, _, _, _, _, _, _, _, _, rfl⟩ := alloc.1
  change ScriptImage script call.mem
  exact image.trace trace

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
