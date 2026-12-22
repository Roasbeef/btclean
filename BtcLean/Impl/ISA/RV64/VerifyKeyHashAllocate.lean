import BtcLean.Impl.ISA.RV64.VerifyKeyHashReuse

/-!
  # The RV64 allocation for the stacked digest

  Both payloads and the entire temporary digest must remain
  readable while the caller constructs the third vector.

  Checked claims:
  * The delete and allocation calls preserve executable text.
  * The checked path allocates twenty bytes and retains the loop registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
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

open VerifySequencePool (respond)
open Core.SequencePool (headers payload)

/-- The real delete released the duplicate. The checked path to
operator new requests twenty fresh bytes and resumes in EvalScript
with the loop registers and both retained items protected. -/
def Allocated (ptr address array fresh : Word) (signature key : List UInt8)
    (out back : State) : Prop :=
  let keep := retained ptr address array signature key
  array = headers 4 ∧ fresh = payload 2 ∧
  ∃ pop call,
    Dropped array fresh key.length out pop ∧ CheckedTrace permissions pop call ∧
    call.pc = coreRV64OperatorNewBase ∧ Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
    TextAccess permissions call.pc coreRV64OperatorNew.size ∧
    call.regs 1 = coreRV64EvalScriptBase + 1912 ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = 20 ∧ respond call = some back ∧
    GetOp.Resumes keep call back ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (payload 2) 20 ∧
    back.pc = coreRV64EvalScriptBase + 1912 ∧ back.regs 10 = payload 2 ∧
    back.regs 8 = array + 48 ∧ back.regs 20 = 20 ∧ LoopRegs out.regs back.regs ∧
    back.mem = cleared (popped out.mem array) array ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript back.mem

/-- A checked trace through the duplicate release preserves
the entire mapped text of any executable function. -/
theorem Dropped.mapped {n : Nat} {base : Word} {image : Array (BitVec 8)}
    (drop : Dropped array fresh n out b) (loaded : Text.Mapped base image out.mem)
    (ex : TextAccess permissions base image.size) : Text.Mapped base image b.mem := by
  obtain ⟨_, path, _, _, _, _, _, _, _, _, _, call, _, _, _, done⟩ := drop
  rw [done, ← call]
  exact path.mapped loaded ex.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The live header after the pop has spare capacity. The
allocation branch reaches the linked operator new and obtains
space separate from the two items and source digest. -/
theorem Hashed.allocateFrom (done : Hashed signature key ptr address array fresh out)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ back, Allocated ptr address array fresh signature key out back := by
  obtain ⟨pop, drop⟩ := done.dropFrom origin size
  obtain ⟨arr, ptrEq, space⟩ := origin.reuse sa kb
  obtain ⟨loaded, ax⟩ :=
    origin.code size .allocate (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨_, top, localVec, _, image, ex, r, dst, stack⟩ := done
  have head := stack.header
  rw [dst] at head
  have mapped := drop.mapped image ex
  have caller := drop.mapped loaded ax
  have saved := drop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pc, loop, heap⟩ := drop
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
    clearCall mapped ex s1 s2 cap.2.1 cap.2.2 writableSlots aligned stored.1 stored.2.1
  rw [← pc] at path
  refine ⟨VerifyWitness.allocate call (payload 2), arr, ptrEq, pop, call, saved, path, target,
    ?_, ?_, link, (same 2 (by decide)).trans s2, by decide, arg, reuseReply target link arg,
    VerifyPairExample.allocated .., space, link, rfl, slot, len, ?_, ?_,
    path.mapped mapped ex.2⟩
  · rw [target]
    exact path.mapped caller ax.2
  · rw [target]
    exact ax
  · intro j hj
    have ne : j ≠ 10 := by simp at hj; omega
    simpa [VerifyWitness.allocate, put, ne] using (same j hj).trans (loop j hj)
  exact writes.trans (congrArg (fun m => cleared m array) heap)

/-- The original hash return reaches the linked twenty-byte allocation. -/
theorem Hashed.allocate (done : Hashed signature key ptr address array fresh out)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ back, Allocated ptr address array fresh signature key out back :=
  done.allocateFrom origin.history size sa kb

/-- For every choice of hash response scratch the actual caller
allocates a separate twenty-byte destination for the digest. -/
theorem allocateResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ back, Allocated ptr address array fresh signature.data key.data out back) := by
  apply (hashReturned seq pk size).continueWith
  intro _ _ _ _ _ _ done origin _
  exact done.allocate origin size (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
