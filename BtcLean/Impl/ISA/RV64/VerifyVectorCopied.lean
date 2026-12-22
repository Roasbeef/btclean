import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopied
import BtcLean.Impl.ISA.RV64.VerifyVectorVacant

/-!
  # Copying the digest into the spare header

  Checked claims:
  * The request moves the twenty computed bytes and frames the specified extra region.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a b out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked interpreter supplies both live addresses and the
twenty-byte length. The resolved copy returns the destination and
places HASH160 of the actual key there, preserving the reservation. -/
theorem Allocated.vectorCopyFrom {extra : Word} {n : Nat}
    (run : Allocated ptr address array fresh signature key out b)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : VectorHashed signature key ptr address array fresh out) :
    DisjointRead extra n (payload 2) 20 →
    ∃ u, Copied ptr address array fresh signature key out u ∧
      Tokenizer.Keeps (Core.StackItems.withRegion (retained ptr address array signature key)
        extra n) (reserved b.mem) u.mem := by
  intro gap
  have loaded := run.vectorMoveFrom origin size
  have head := run.vectorSource done
  have saved := run
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, pc, dst, slot, len, loop,
    mem, mapped⟩ := run
  obtain ⟨_, top, digest, source, _, ex, _, _, stack⟩ := done
  have s2 := (loop 2 (by decide)).trans top
  obtain ⟨call, path, target, link, toPtr, fromPtr, count, held, index, width, src, effect⟩ :=
    transfer mapped ex s2 dst slot len stack.contents.2.2.2.1 head.1 head.2.1
  rw [← pc] at path
  have aligned := (held 2 (by decide)).trans s2
  have read := source.1.2.1
  have range : Span (retained ptr address (headers 4) signature key) (reader 20) 20 :=
    protectSpan (regionSpan live (by decide))
  let prior := retained ptr address (headers 4) signature key
  let more := Core.StackItems.withRegion prior extra n
  have sub : ∀ a, prior a → more a := fun _ h => .inl h
  have room := Core.StackItems.extendFresh space gap
  have even : call.regs 1 &&& ~~~1 = call.regs 1 := by rw [link]; decide
  obtain ⟨u, via, result⟩ := Memmove.invoke (r := call.regs) (n := 20)
    (effect.symm ▸ loaded) (VerifySequencePool.moves _)
    (by rw [aligned]; decide) even count (by decide) (by decide)
    (fromPtr.symm ▸ read) (fromPtr.symm ▸ range.mono sub) (toPtr.symm ▸ room.2.1)
    (toPtr.symm ▸ room.1.2.2)
  have eta : (⟨0 + coreRV64MemmovePLTBase, call.regs, call.mem⟩ : State) = call := by
    rw [← target]
  rw [eta] at via result
  rw [link, aligned, fromPtr, toPtr] at via
  have keep := result.1.2.2
  rw [effect] at keep
  obtain ⟨back, value, bytes⟩ := result.restrict sub
  refine ⟨u, ⟨b, call, saved, path, target, effect, via.restrict sub range,
    back.1.trans link, value.trans toPtr,
    (back.2.1 8 (by decide)).trans index, (back.2.1 20 (by decide)).trans width,
    (back.2.1 25 (by decide)).trans src,
    fun j hj => (held.resume back j hj).trans (loop j hj), back.2.2, ?_⟩, keep⟩
  rw [fromPtr, toPtr, effect, mem] at bytes
  intro i hi
  have fit : i < 20 := by simpa only [Hash160.hash160_length] using hi
  have clear : DisjointRead (headers 4 + 48) 24 (reader 20) 20 := away (by decide)
  exact (bytes i fit).trans ((reservedFrame.byte clear fit).trans
    ((clearedFrame.byte clear fit).trans
      ((poppedFrame.byte (away (by decide)) fit).trans (digest.2 i hi))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
