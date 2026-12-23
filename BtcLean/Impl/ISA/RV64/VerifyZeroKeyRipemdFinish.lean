import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRipemd

/-!
  # Finishing HASH160 of an empty vector

  Checked claims:
  * The existing byte-level responses place the digest in the allocated vector.
  * Reads outside the hash contexts, scratch and result remain unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The method reads all 32 actual bytes and returns a receiver
buffering the SHA-256 result, leaving the loaded images in place. -/
theorem EmptyRipemdWriting.buffer
    (entry : EmptyRipemdWriting sig hash signature key ptr address array
    fresh one two x z v w u start) (third : Memory) :
    let y := ripemdWritten third u
    Core.Ripemd.Buffered y.mem ripemdReceiver (Sha256.sha256 key) ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript y.mem ∧ HashText y.mem := by
  obtain ⟨previous, _, _, _, _, _, _, _, ctx, src, len, _, init, _, digest,
    image, helpers⟩ := entry
  have frame : Scan.Framed u.mem (ripemdWritten third u).mem 0x7000 3224 := by
    intro a n gap
    exact ripemdWriteRead ctx third (by simpa using gap.storeField 0 scratchSize (by decide))
      (gap.storeField 2784 96 (by decide))
  refine ⟨?_, framedText frame image previous.1.writing.exec, helpers.framed frame⟩
  have count : u.regs 12 = word (Sha256.sha256 key).length := by
    rw [len, Sha256.sha256_length]; rfl
  have write := Core.Ripemd.written init count (Sha256.sha256_length key) digest
  simp only [ripemdWritten, returned, ctx, src]
  exact write.after (scratchFrame _ _) (away (by decide))

/-- The Finalize call uses the live receiver reference and 20-byte
result allocation, with the SHA-256 bytes still pending. -/
def EmptyRipemdFinalizing (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (one two three : Memory) (x z v w u t : State)
    (start : State → Prop) : Prop :=
  EmptyRipemdWriting sig hash signature key ptr address array fresh one two x z v w u start ∧
  CheckedTrace permissions (ripemdWritten three u) t ∧ t.mem = (ripemdWritten three u).mem ∧
  (∀ j, j ∉ [1, 11] → t.regs j = (ripemdWritten three u).regs j) ∧
  t.pc = coreRV64Ripemd160FinalizeBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13070 ∧
  t.regs 2 = child sp ∧ t.regs 10 = ripemdReceiver ∧ t.regs 11 = reader 20 ∧
  Core.Ripemd.Buffered t.mem ripemdReceiver (Sha256.sha256 key) ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript t.mem ∧ HashText t.mem

/-- For any allowed scratch contents, the caller invokes Finalize
on the reference returned by Write. -/
theorem EmptyRipemdWriting.finalizing
    (entry : EmptyRipemdWriting sig hash signature key ptr address array
    fresh one two x z v w u start) (third : Memory) :
    ∃ t, EmptyRipemdFinalizing sig hash signature key ptr address array fresh one two third
      x z v w u t start := by
  obtain ⟨y, hy⟩ : ∃ y, ripemdWritten third u = y := ⟨_, rfl⟩
  have buffer := entry.buffer third
  have original := entry
  obtain ⟨previous, _, _, _, _, _, link, top, ctx, _, _, dst, _⟩ := entry
  have ex := previous.1.writing.exec
  dsimp only at buffer
  rw [hy] at buffer
  obtain ⟨state, image, helpers⟩ := buffer
  have spEq : (ripemdWritten third u).regs 2 = child sp := top
  have ref : (ripemdWritten third u).regs 10 = ripemdReceiver := ctx
  have output : (ripemdWritten third u).regs 25 = reader 20 := dst
  have pc : (ripemdWritten third u).pc = coreRV64EvalScriptBase + 13064 := link
  rw [hy] at spEq ref output pc
  obtain ⟨t, run, target, ret, recv, dest, same, mem⟩ := ripemdFinalizeLink image ex ref output
  rw [← pc] at run
  change CheckedTrace permissions y t at run
  refine ⟨t, original, ?_, ?_, ?_, target, ret, (same 2 (by decide)).trans spEq,
    recv, dest, ?_, run.mapped image ex.2, helpers.after run⟩
  · rw [hy]; exact run
  · rw [hy]; exact mem
  · rw [hy]; exact same
  rw [mem]
  exact state

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open Eval.Payload.Sequence (protect)
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The original allocation is distinct from every live item
and every slot in the grown stack array. -/
theorem EmptyWriting.destination
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start) :
    Core.Heap.Fresh (protect live [(ptr, signature), (address, key), (fresh, key)] array 4)
      permissions.readable permissions.writable 0 0 (reader 20) 20 := by
  obtain ⟨_, _, _, _, _, _, _, before, _⟩ := entry.prior
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := before.1.1
  exact space

/-- Finalize places the exact HASH160 of the selected key in the
allocated result, even with arbitrary fourth-call scratch. -/
theorem EmptyRipemdFinalizing.digest
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address array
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
theorem EmptyRipemdFinalizing.read {a : Word} {n : Nat}
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address array fresh one two three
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
theorem EmptyRipemdFinalizing.holds
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address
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

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
