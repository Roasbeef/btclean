import BtcLean.Impl.ISA.RV64.VerifyKeyHashAllocate
import BtcLean.Impl.ISA.RV64.VerifyVectorDrop
import BtcLean.Impl.ISA.RV64.VerifyVectorReuse

/-!
  # Allocating the replacement item

  Checked claims:
  * The linked allocator reuses the released slot without disturbing either earlier header.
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
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The live header after the pop has spare capacity. The
allocation branch reaches the linked operator new and obtains
space separate from the two items and source digest. -/
theorem VectorHashed.allocateFrom (done : VectorHashed signature key ptr address array fresh out)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (pos : 0 < key.length) (size : hash.length = 20) (sa : signature.length ≤ 520) (kb :
      key.length ≤ 520) :
    ∃ back, Allocated ptr address array fresh signature key out back := by
  obtain ⟨pop, drop⟩ := done.dropFrom origin size pos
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
