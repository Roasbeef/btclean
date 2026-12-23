import BtcLean.Impl.ISA.RV64.VerifyKeyHashVacant
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyAllocate
import BtcLean.Impl.ISA.RV64.VerifyVectorCopyFrame

/-!
  # The source and target of the digest transfer

  Checked claims:
  * The local digest survives the replacement stores and the move import remains resolved.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {b out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages

/-- The source header still describes the complete local digest
when operator new returns its destination. -/
theorem EmptyAllocated.vectorSource
    (run : EmptyAllocated ptr address array fresh signature key out b)
    (done : VectorHashed signature key ptr address array fresh out) :
    Core.Output.Header b.mem (child sp + 816) (reader 20)
      (reader 20 + 20) (reader 20 + 20) := by
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  have gap : DisjointRead (sp + 64) 8 (child sp + 816) 24 := away (by decide)
  have dst : DisjointRead (headers 4 + 48) 24 (child sp + 816) 24 := away (by decide)
  have tag : DisjointRead VerifySequencePool.tag 8 (child sp + 816) 24 := away (by decide)
  apply done.2.2.1.1.after
  intro i hi
  rw [stampedFrame _ _ (tag.field i 8 hi), clearedFrame _ _ (dst.field i 8 hi),
    poppedFrame _ _ (gap.field i 8 hi)]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The resolved memmove stub and its slot are outside the
stack end and the six stores to the newly reserved header. -/
theorem EmptyAllocated.vectorMoveFrom
    (run : EmptyAllocated ptr address array fresh signature key out b)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 (reserved b.mem) := by
  obtain ⟨mapped, ex, rd, link, bit⟩ := origin.move size
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := run
  rw [mem]
  have gap : DisjointRead (headers 4 + 48) 24 (0 + coreRV64MemmovePLTBase)
      coreRV64MemmovePLT.size := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (0 + coreRV64MemmoveSlot) 8 := away (by decide)
  refine ⟨reservedFrame.mapped gap (stampedFrame.mapped (away (by decide))
    (clearedFrame.mapped gap (poppedFrame.mapped (away (by decide)) mapped))), ex, rd, ?_, bit⟩
  rw [reservedFrame _ _ slot, stampedFrame _ _ (away (by decide)),
    clearedFrame _ _ slot, poppedFrame _ _ (away (by decide))]
  exact link

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
