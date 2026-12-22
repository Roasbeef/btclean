import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdWritten
import BtcLean.Crypto.Hash160

/-!
  # RV64 Core receives the selected HASH160

  Finalize reads the count and digest bytes from the receiver.
  The caller can read the resulting local vector using its own
  three-word header.

  Checked claims:
  * The allocation is separate from the three original items.
  * The vector holds exactly HASH160 of the second unlocking push.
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

open Eval.Payload.Sequence (protect)

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The original allocation is distinct from every live item
and every slot in the grown stack array. -/
theorem Writing.destination
    (entry : Writing sig hash signature key ptr address array fresh x start) :
    Core.Heap.Fresh (protect live [(ptr, signature), (address, key), (fresh, key)] array 4)
      permissions.readable permissions.writable 0 0 (reader 20) 20 := by
  obtain ⟨_, _, _, _, _, _, _, before, _⟩ := entry.prior
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := before.1.1
  exact space

/-- The final primitive writes the requested 20 bytes into the
destination supplied by the interpreter and returns no value. -/
def ripemdFinalized (scratch : Memory) (t : State) : State :=
  returned t 0xdead scratch (Core.Ripemd.finalize t.mem (t.regs 10) (t.regs 11))

omit supplied in
/-- Finalize changes only the scratch, the 96-byte context and
the allocated result buffer. -/
theorem ripemdFinalizeRead {a : Word} {n : Nat} (ctx : t.regs 10 = ripemdReceiver)
    (dest : t.regs 11 = reader 20) (fourth : Memory)
    (low : DisjointRead 0x7000 scratchSize a n) (high : DisjointRead ripemdReceiver 96 a n)
    (dst : DisjointRead (reader 20) 20 a n) :
    readLE (ripemdFinalized fourth t).mem a n = readLE t.mem a n := by
  simp only [ripemdFinalized, returned, ctx, dest]
  exact (scratchFrame fourth _ a n low).trans (Core.Ripemd.finalizeRead high dst)

/-- Finalize places the exact HASH160 of the selected key in the
allocated result, even with arbitrary fourth-call scratch. -/
theorem RipemdFinalizing.digest (entry : RipemdFinalizing sig hash signature key ptr address array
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
theorem RipemdFinalizing.read {a : Word} {n : Nat}
    (entry : RipemdFinalizing sig hash signature key ptr address array fresh one two three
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
theorem RipemdFinalizing.holds (entry : RipemdFinalizing sig hash signature key ptr address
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
