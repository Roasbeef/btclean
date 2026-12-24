import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullSkip
import BtcLean.Impl.ISA.RV64.VerifyVectorFramedResult

/-!
  # Releasing the RV64 public key above OP_0

  Only the public key has a buffer. The checked release returns to the
  signature pop, whose null branch jumps over the second release.

  Checked claims:
  * The only delete consumes the original key with its exact byte count.
  * The signature pop retains the first slot, all depth registers and the image.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (sp)
open Core.SequencePool (headers payload)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {v x : State} {ctx : LoopFrame}

open Tokenizer (word)
open Core.StackItems (prior)

/-- The interpreter releases the key and consumes the empty signature
without another delete. The next load reads the decision byte. -/
structure NullOperandsReleased (key : List UInt8) (v x : State) : Prop where
  /-- The trace consists of one checked delete and a service-free continuation. -/
  path : ∃ u, DeleteAt (payload 1) key.length (coreRV64EvalScriptBase + 7398) v u ∧
    CheckedTrace permissions u x
  /-- The sized delete count represents every key byte without truncation. -/
  count : (word key.length).toNat = key.length
  /-- The null branch skips the reload required after a second delete. -/
  pc : x.pc = coreRV64EvalScriptBase + 7442
  /-- The first header address is already in the destination register. -/
  slot : x.regs 25 = headers 4
  /-- The interpreter retains the loop and depth registers. -/
  regs : DepthRegs v.regs x.regs
  /-- Both items have been removed from the original allocation. -/
  mem : x.mem = emptyItems v.mem (headers 4)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- In either saved-stack layout the key is released, the null
signature is skipped and both stack end writes are accounted for. -/
theorem VectorFramedResult.consumeNull
    (entry : VectorFramedResult hash [] key 0 (payload 1) (headers 4) false v ctx)
    (size : hash.length = 20) (pos : 0 < key.length) (bound : key.length ≤ 520) :
    ∃ x, NullOperandsReleased key v x := by
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  obtain ⟨contents, owned, slots⟩ := entry.active.store.contents
  have gap : DisjointRead (sp + 64) 8 (headers 4) 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  have pub := (owned.fresh (ptr := payload 1) (by simp) pos).1.1
  obtain ⟨image, ex⟩ := entry.active.image.interpreter size
  obtain ⟨a, path, pc, link, arg, count, keep, mem⟩ :=
    releaseKey (by decide) image ex entry.success head entry.active.store.header slots.1.2.1
      (by decide)
      gap contents.tail.head pub
  rw [← entry.pc] at path
  have release := entry.active.image.deleteAt (length := key.length) size path pc link
    (by decide) ((keep.1 2 (by decide)).trans top) arg pub count
  have mapped := path.mapped image ex.2
  rw [mem] at mapped
  obtain ⟨x, steps, target, slot, hold, same⟩ :=
    skipNullSignature (r := a.regs) mapped ex ((keep.1 9 (by decide)).trans head)
      entry.active.store.header.1 slots.1.2.1 (by decide) gap contents.head.1.1
  rw [← link, ← mem] at steps
  refine ⟨x, ⟨_, release, steps⟩, ?_, target, slot, keep.trans hold, same⟩
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The release and the null-pointer branch preserve the checked image. -/
theorem NullOperandsReleased.image
    (released : NullOperandsReleased key v x) (image : ImageAt hash v.mem) :
    ImageAt hash x.mem := by
  obtain ⟨_, drop, skip⟩ := released.path
  exact (drop.image image).trace skip

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
