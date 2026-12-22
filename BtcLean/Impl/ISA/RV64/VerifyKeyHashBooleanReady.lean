import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanChoice

/-!
  # The two RV64 Core Boolean destinations

  The digest is dead before operator new may reissue its first
  byte. The empty result needs neither a pointer nor a library call.

  Checked claims:
  * Only equality allocates one byte. The other branch selects null.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The one-byte result allocation is separate from the reader,
array, caller and the two original unlocking items. -/
theorem HandlerHistory.booleanSpace
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
  obtain ⟨_, _, space⟩ := origin.reuse sa kb
  have small {p : Word → Prop} (h : Span p (payload 2) 20) : Span p (payload 2) 1 := by
    simpa using h.field 0 1 (by decide)
  exact ⟨⟨space.1.1, small space.1.2.1, small space.1.2.2⟩, small space.2.1,
    by decide, by decide, away (by decide)⟩

/-- The clear-flag call supplies the same one-byte destination. -/
theorem FromHandler.booleanSpace
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1 :=
  origin.history.booleanSpace sa kb

/-- Only the one-byte branch invokes the linked allocator. Every
other register and guest byte used to build the vector is shared
by the empty and nonempty continuations. -/
def BooleanReady (keep : Word → Prop) (bit : Bool) (s t : State) : Prop :=
  (if bit then
    ∃ call, CheckedTrace permissions s call ∧ call.pc = coreRV64OperatorNewBase ∧
      Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
      TextAccess permissions call.pc coreRV64OperatorNew.size ∧
      call.regs 1 = coreRV64EvalScriptBase + 6354 ∧ call.regs 2 = child sp ∧
      (child sp).toNat % 16 = 0 ∧ call.regs 10 = 1 ∧
      respond call = some t ∧ GetOp.Resumes keep call t ∧
      Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 1 ∧
      t = VerifyWitness.allocate call (payload 2)
   else CheckedTrace permissions s t) ∧
  (if bit then t.pc = coreRV64EvalScriptBase + 6354 ∧ t.regs 10 = payload 2
   else t.pc = coreRV64EvalScriptBase + 6356 ∧ t.regs 15 = 0) ∧
  t.regs 25 = headers 4 + 48 ∧ t.regs 26 = booleanVector bit ∧
  t.regs 8 = booleanLength bit ∧ DepthRegs s.regs t.regs ∧ t.mem = s.mem

/-- The pool call on a match and the direct jump on a mismatch
both reach the actual destination register and join point. -/
theorem Choice.provide {bit : Bool} {keep : Word → Prop}
    (choice : Choice bit s t)
    (image : ImageAt hash s.mem) (size : hash.length = 20) (top : s.regs 2 = child sp)
    (space : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ u, BooleanReady keep bit t u := by
  obtain ⟨path, pc, len, slot, src, check, saved, _, value⟩ := choice
  have current := image.trace path
  obtain ⟨code, ex⟩ := current.interpreter size
  cases bit
  · change t.pc = coreRV64EvalScriptBase + 6332 at pc
    obtain ⟨u, direct, site, zero, dst, same, bit, held, mem⟩ :=
      emptyBoolean (r := t.regs) code ex
    rw [← pc] at direct
    exact ⟨u, direct, ⟨site, zero⟩, dst.trans slot, same.trans src, bit.trans check, held, mem⟩
  change t.pc = coreRV64EvalScriptBase + 6336 at pc
  have base := (saved.1 2 (by decide)).trans top
  obtain ⟨call, jump, target, link, request, dst, same, bit, held, mem⟩ :=
    trueBoolean code ex base len value
  rw [← pc] at jump
  refine ⟨VerifyWitness.allocate call (payload 2),
    ⟨call, jump, target, ?_, ?_, link, (held.1 2 (by decide)).trans base, by decide, request,
      booleanReply target link request, VerifyPairExample.allocated .., space, rfl⟩,
    ⟨link, rfl⟩, dst.trans slot, same.trans src, bit.trans check, ⟨?_, held.2⟩, mem⟩
  · rw [target, mem]
    exact current.mapped size (imageIndex coreRV64OperatorNewBase) rfl (by decide)
  · rw [target]
    exact executable .allocate (by decide)
  intro j hj
  have ne : j ≠ 10 := by simp at hj; omega
  simpa [VerifyWitness.allocate, put, ne] using held.1 j hj

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
