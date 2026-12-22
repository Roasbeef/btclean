import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdFinalized
import BtcLean.Impl.ISA.RV64.VerifyVectorRipemdWritten

/-!
  # The digest of the copied key

  Checked claims:
  * The returned buffer holds HASH160 of the key and disjoint reads agree with entry.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open Eval.Payload.Sequence (protect)
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The original allocation is distinct from every live item
and every slot in the grown stack array. -/
theorem VectorWriting.destination
    (entry : VectorWriting sig hash signature key ptr address array fresh x start) :
    Core.Heap.Fresh (protect live [(ptr, signature), (address, key), (fresh, key)] array 4)
      permissions.readable permissions.writable 0 0 (reader 20) 20 := by
  obtain ⟨_, _, _, _, _, _, _, before, _⟩ := entry.prior
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := before.1.1
  exact space

/-- Finalize places the exact HASH160 of the selected key in the
allocated result, even with arbitrary fourth-call scratch. -/
theorem VectorRipemdFinalizing.digest
    (entry : VectorRipemdFinalizing sig hash signature key ptr address array
    fresh one two three x z v w u t start) (fourth : Memory)
    (i : Nat) (hi : i < (Hash160.hash160 key).length) :
    (ripemdFinalized fourth t).mem (reader 20 + word i) = (Hash160.hash160 key)[i].toBitVec := by
  obtain ⟨_, _, _, _, _, _, _, ctx, dst, state, _⟩ := entry
  have lo : DisjointRead 0x7000 scratchSize (reader 20) 20 := away (by decide)
  have gap : DisjointRead ripemdReceiver 96 (reader 20) 20 := away (by decide)
  simp only [ripemdFinalized, returned, ctx, dst]
  exact ((scratchFrame fourth _).byte lo (hi.trans_le (Hash160.hash160_length key).le)).trans
    (state.digest gap i hi)

/-- Every read disjoint from the scratch, both hash contexts,
the SHA-256 temporary and the output is unchanged from SHA Write. -/
theorem VectorRipemdFinalizing.read {a : Word} {n : Nat}
    (entry : VectorRipemdFinalizing sig hash signature key ptr address array fresh one two three
      x z v w u t start) (fourth : Memory)
    (low : DisjointRead 0x7000 scratchSize a n)
    (sha : DisjointRead receiver 104 a n)
    (tmp : DisjointRead intermediate 32 a n)
    (ri : DisjointRead ripemdReceiver 96 a n)
    (dst : DisjointRead (reader 20) 20 a n) :
    readLE (ripemdFinalized fourth t).mem a n = readLE x.mem a n := by
  obtain ⟨incoming, _, mem, _, _, _, _, ctx, dest, _⟩ := entry
  obtain ⟨ctor, init, _, same, _, _, _, _, recv, _⟩ := incoming
  obtain ⟨_, _, _, _, _, _, built, _⟩ := init
  obtain ⟨prior, _, reply, _⟩ := ctor
  rw [ripemdFinalizeRead ctx dest fourth low ri dst, mem, ripemdWriteRead recv three low ri,
    same, built, constructedRipemd_read v.mem (low.storeField 1600 32 (by decide)) ri, reply,
    finalizeRead prior.context prior.output two low sha tmp, prior.mem]
  exact writeRead prior.writing.context one low sha

/-- The three header words still point at the result, so the
actual local vector contains exactly HASH160 of the key. -/
theorem VectorRipemdFinalizing.holds
    (entry : VectorRipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    Core.Output.Holds (ripemdFinalized fourth t).mem (child sp + 816)
      (reader 20) (reader 20 + 20) (Hash160.hash160 key) := by
  refine ⟨?_, entry.digest fourth⟩
  rw [Hash160.hash160_length, show word 20 = 20 from rfl]
  apply entry.1.1.1.writing.result.after
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp + 816) 24 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  have tmp : DisjointRead intermediate 32 (child sp + 816) 24 := away (by decide)
  have ri : DisjointRead ripemdReceiver 96 (child sp + 816) 24 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp + 816) 24 := away (by decide)
  exact entry.read fourth (low.field i 8 hi) (sha.field i 8 hi)
    (tmp.field i 8 hi) (ri.field i 8 hi) (dst.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
