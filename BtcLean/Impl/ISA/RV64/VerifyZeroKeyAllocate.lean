import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDrop

/-!
  # Allocating the digest after an empty-key pop

  Checked claims:
  * The measured allocation at +1912 receives twenty fresh bytes.
  * The original buffer, earlier slots and interpreter text survive the private update.
  * The new index is three.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequenceFixture (imageIndex)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (payload)
open Core.SequencePool (headers)
open Eval.Dup (LoopRegs)
open VerifySequencePool (permissions)
open VerifySequenceFixture (kept)
open Flagged (zeroKeyReply zeroKeyReply_digest)
open VerifySequencePool (give tag unchanged)

/-- The private allocator changes only its own index word. -/
def stamped (m : Memory) : Memory := store64 m tag (Tokenizer.word 3)

/-- The index update cannot change any read disjoint from the tag. -/
theorem stampedFrame {m : Memory} : Scan.Framed m (stamped m) tag 8 :=
  fun _ _ gap => gap.read_store ..

/-- The allocator call follows the null pop, protects all earlier
items and returns slot two with the updated private word. -/
def EmptyAllocated (ptr address array fresh : Word) (signature key : List UInt8)
    (out back : State) : Prop :=
  let keep := retained ptr address array signature key
  array = headers 4 ∧ fresh = 0 ∧
  ∃ pop call,
    EmptyDropped array out pop ∧ CheckedTrace permissions pop call ∧
    call.pc = coreRV64OperatorNewBase ∧ Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
    TextAccess permissions call.pc coreRV64OperatorNew.size ∧
    call.regs 1 = coreRV64EvalScriptBase + 1912 ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = 20 ∧ zeroKeyReply call = some back ∧
    GetOp.Resumes keep call back ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 20 ∧
    back.pc = coreRV64EvalScriptBase + 1912 ∧ back.regs 10 = payload 2 ∧
    back.regs 8 = array + 48 ∧ back.regs 20 = 20 ∧ LoopRegs out.regs back.regs ∧
    back.mem = stamped (cleared (popped out.mem array) array) ∧
    call.mem = cleared (popped out.mem array) array ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript back.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the actual digest link with a null duplicate the request
allocates twenty bytes and advances the private index to three. -/
theorem VectorHashed.allocateEmpty
    (done : VectorHashed signature key ptr address array fresh out)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ back, EmptyAllocated ptr address array fresh signature key out back ∧
      VerifySequencePool.index back.mem = 3 := by
  obtain ⟨pop, drop⟩ := done.dropEmpty origin
  obtain ⟨arr, ptrEq, _, mark, reserve⟩ := origin.reserve sa kb
  obtain ⟨loaded, ax⟩ :=
    origin.code size .allocate (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨_, top, localVec, _, image, ex, r, dst, stack⟩ := done
  have head := stack.header
  rw [dst] at head
  have mapped := drop.1.mapped image ex.2
  have caller := drop.1.mapped loaded ax.2
  have saved := drop
  obtain ⟨run, pc, endPtr, loop, heap⟩ := drop
  have s1 := (loop 9 (by decide)).trans origin.stack
  have s2 := (loop 2 (by decide)).trans top
  have cap := head.setFinish (array + 48)
  have gap : DisjointRead (sp + 64) 8 (child sp + 816) 24 := away (by decide)
  have stored := localVec.1.after (out := pop.mem) (fun i hi => by
    rw [heap, popped]
    exact (gap.field i 8 hi).read_store ..)
  have writableSlots := stack.contents.2.2.2.1
  rw [← show pop.mem = store64 out.mem (sp + 56 + 8) (array + 48) from heap] at cap
  have aligned : array.toNat % 8 = 0 := by rw [arr]; decide
  obtain ⟨call, path, target, link, arg, same, slot, len, writes⟩ :=
    clearNullCall mapped ex s1 s2 endPtr cap.2.2 writableSlots aligned stored.1 stored.2.1
  rw [← pc] at path
  have index := (unchanged path).trans ((unchanged run).trans mark)
  obtain ⟨reply, abi, space, next⟩ := zeroKeyReply_digest target link arg index reserve
  refine ⟨give call (payload 2) 3, ⟨arr, ptrEq, pop, call, saved, path, target,
    ?_, ?_, link, (same 2 (by decide)).trans s2, by decide, arg, reply,
    abi, space, link, rfl, slot, len, ?_, ?_,
    writes.trans (congrArg (fun m => cleared m array) heap),
    abi.2.2.mapped (keepLow (kept (by decide +kernel))) (path.mapped mapped ex.2)⟩, next⟩
  · rw [target]
    exact path.mapped caller ax.2
  · rw [target]
    exact ax
  · intro j hj
    have ne : j ≠ 10 := by simp at hj; omega
    simpa [give, VerifyWitness.allocate, put, ne] using (same j hj).trans (loop j hj)
  exact congrArg stamped (writes.trans (congrArg (fun m => cleared m array) heap))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
