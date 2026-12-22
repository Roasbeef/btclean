import BtcLean.Impl.ISA.RV64.VerifyKeyHashDrop
import BtcLean.Impl.ISA.RV64.VerifyVectorLive
import BtcLean.Impl.ISA.RV64.VerifyVectorReturned

/-!
  # Releasing the allocated copy above a possibly null signature

  Checked claims:
  * The pop reads the actual third header and uses the exact key length in the delete call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open VerifySequenceFixture (imageIndex access)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.StackItems (prior)
open VerifySequencePool (atDelete)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller uses the checked end pointer, the owned third slot
and the linked delete entry to release the duplicate with its
original capacity and retain the caller's loop registers. -/
theorem VectorHashed.dropFrom (done : VectorHashed signature key ptr address array fresh out)
    (handler : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (pos : 0 < key.length) : ∃ back, Dropped array fresh key.length
      out back := by
  obtain ⟨pc, top, _, _, image, ex, r, dst, stack⟩ := done
  obtain ⟨contents, owned, slots⟩ := stack.contents
  have head := stack.header
  rw [dst] at head
  have third := contents.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  have nz := (owned.fresh (ptr := fresh) (bytes := key) (by simp) pos).1.1
  have aligned : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have gap : DisjointRead (sp + 64) 8 array 96 :=
    (slots.apart (prior _ (kept (by decide)))).flip
  obtain ⟨call, path, target, link, arg, length, same, effect⟩ :=
    popCall image ex handler.stack head slots.1.2.1 aligned gap third nz
  rw [← pc] at path
  obtain ⟨loaded, access⟩ :=
    handler.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, call, path, target, ?_, ?_, link,
    (same 2 (by decide)).trans top, by decide, arg, nz, length, effect, atDelete target,
    link, same, effect⟩
  · rw [target]; exact path.mapped loaded access.2
  rw [target]
  exact access

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
