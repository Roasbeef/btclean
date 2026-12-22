import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalsePublish
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullSelect

/-!
  # Returning to the RV64 loop with a false CHECKSIG result

  The first slot is reused for the false Boolean. Core checks the
  new depth with the original alternate stack and returns to the
  loop without allocating or copying a result payload.

  Checked claims:
  * Only the key is released before the empty result is published.
  * The exact false stack, loop registers and code image reach offset 508.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (away)
open Core.SequencePool (headers payload)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {v : State} {ctx : LoopFrame}

open Eval.Dup (LoopRegs)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The only delete releases the key. The remaining checked instructions
publish a false result and reach the loop with the caller's image intact. -/
structure NullFalseDepth (hash key : List UInt8) (v z : State) : Prop where
  /-- Only the exact key release intervenes between the helper and the loop. -/
  path : ∃ x, NullOperandsReleased key v x ∧ CheckedTrace permissions x z
  /-- The caller can resume with the original loop registers. -/
  keep : LoopRegs v.regs z.regs
  /-- The first header is null and the outer stack contains one element. -/
  mem : z.mem = falseStack v.mem
  /-- No write has altered the code or the commitment in the locking script. -/
  image : ImageAt hash z.mem
  /-- The loop will next advance the opcode position. -/
  pc : z.pc = coreRV64EvalScriptBase + 508

/-- With either saved-stack layout, the linked CHECKSIG continuation
releases the key, consumes the null signature and publishes false.
The depth checks return to the loop on the same image. -/
theorem VectorFramedResult.nullDepth
    (entry : VectorFramedResult hash [] key 0 (payload 1) (headers 4) false v ctx)
    (size : hash.length = 20) (pos : 0 < key.length) (bound : key.length ≤ 520) :
    ∃ z, NullFalseDepth hash key v z := by
  obtain ⟨x, released⟩ := entry.consumeNull size pos bound
  obtain ⟨w, steps, here, slot, source, _, keep, same⟩ := released.select entry size
  have image := (released.image entry.active.image).trace steps
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have before := released.regs.trans keep
  obtain ⟨y, push, pc, pub, mem⟩ := publishFalse image size here
    ((before.1 2 (by decide)).trans top) ((before.1 9 (by decide)).trans head)
    slot source (same.trans released.mem) entry.op
  have live := before.trans pub
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := entry.active.control
  have after := image.trace push
  obtain ⟨mapped, ex⟩ := after.interpreter size
  obtain ⟨z, check, loc, kept, next⟩ :=
    checkResultDepth (array := headers 4) (last := headers 4 + 96) mapped ex
      ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans head)
      (live.2.trans entry.inverse)
      (mem.symm ▸ (falseStack_header entry.active.store.header).1)
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), alt])
      (by rw [mem, falseStack_read _ (away (by decide)) (away (by decide))
        (away (by decide)), stop])
  rw [← pc] at check
  exact ⟨z, ⟨x, released, (steps.trans push).trans check⟩,
    fun i hi => (kept i hi).trans (live.1 i hi), next.trans mem, after.trace check, loc⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
