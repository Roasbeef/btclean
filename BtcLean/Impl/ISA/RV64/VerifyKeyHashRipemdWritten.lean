import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdWriting

/-!
  # The RV64 Core RIPEMD-160 Write response

  The caller forwards the returned receiver reference to
  Finalize. The service reads the first 32 bytes of the live
  temporary and can change the callee stack independently.

  Checked claims:
  * The buffered bytes equal SHA-256 of the selected key.
  * The same 20-byte result allocation reaches Finalize.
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

/-- The first RIPEMD-160 method returns its incoming receiver. -/
def ripemdWritten (scratch : Memory) (u : State) : State :=
  returned u (u.regs 10) scratch (Core.Ripemd.write u.mem (u.regs 10) (u.regs 11) (u.regs 12))

/-- The response changes only the 96-byte receiver and scratch. -/
theorem ripemdWriteRead {a : Word} {n : Nat} (ctx : u.regs 10 = ripemdReceiver)
    (scratch : Memory) (low : DisjointRead 0x7000 scratchSize a n)
    (high : DisjointRead ripemdReceiver 96 a n) :
    readLE (ripemdWritten scratch u).mem a n = readLE u.mem a n := by
  simp only [ripemdWritten, returned, ctx]
  exact (scratchFrame scratch _ a n low).trans (Core.Ripemd.writeFramed _ _ _ _ _ _ high)

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The method reads all 32 actual bytes and returns a receiver
buffering the SHA-256 result, leaving the loaded images in place. -/
theorem RipemdWriting.buffer (entry : RipemdWriting sig hash signature key ptr address array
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
def RipemdFinalizing (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (one two three : Memory) (x z v w u t : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop :=
  RipemdWriting sig hash signature key ptr address array fresh one two x z v w u start ∧
  CheckedTrace permissions (ripemdWritten three u) t ∧ t.mem = (ripemdWritten three u).mem ∧
  (∀ j, j ∉ [1, 11] → t.regs j = (ripemdWritten three u).regs j) ∧
  t.pc = coreRV64Ripemd160FinalizeBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13070 ∧
  t.regs 2 = child sp ∧ t.regs 10 = ripemdReceiver ∧ t.regs 11 = reader 20 ∧
  Core.Ripemd.Buffered t.mem ripemdReceiver (Sha256.sha256 key) ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript t.mem ∧ HashText t.mem

/-- For any allowed scratch contents, the caller invokes Finalize
on the reference returned by Write. -/
theorem RipemdWriting.finalizing (entry : RipemdWriting sig hash signature key ptr address array
    fresh one two x z v w u start) (third : Memory) :
    ∃ t, RipemdFinalizing sig hash signature key ptr address array fresh one two third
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
