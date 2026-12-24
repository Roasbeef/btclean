import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteSteps

/-!
  # The comparison point in the deletion loop

  After the pending range is copied the two cursors agree. The next
  step tests the canonical signature push at that position.

  Checked claims:
  * The result contains the previous bytes followed by the pending range.
  * Both cursors now address the same token boundary.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The loop memory at a comparison or reader call. The local iterator
marks the next byte to compare against the encoded pattern. -/
structure DeleteView (hash signature kept : List UInt8) (data : Word) (r : Nat → Word)
    (cursor : Nat) (m : Memory) : Prop where
  /-- The locking program and the canonical signature push are intact. -/
  inputs : DeleteInputs hash signature data m
  /-- The routine still holds the caller's environment. -/
  saved : DeleteSaved r m
  /-- The iterator, length and temporary pointers all agree. -/
  locals : DeleteLocals m (lockAt cursor) kept.length
  /-- The temporary script contains the bytes kept so far. -/
  result : Core.ScriptRange m (resultAt 0) (resultAt kept.length) kept

/-- The empty move, count update and full optional byte copy reach
the comparison point with both cursors at the supplied boundary. -/
theorem DeleteLoop.append (h : DeleteLoop hash signature kept data r idx (idx + n) removed s)
    (size : hash.length = 20) (src : idx + n ≤ 25) (dst : kept.length + n ≤ 25) :
    ∃ t, DeleteSteps s t ∧ Framed s.mem t.mem deleteScratch 336 ∧
      t.pc = coreRV64FindAndDeleteBase + 198 ∧
      DeleteRegs r t.regs (lockAt (idx + n)) (kept.length + n) removed ∧
      DeleteView hash signature (kept ++ lockSlice hash idx n) data r (idx + n) t.mem := by
  obtain ⟨a, move, pc, mem, args⟩ := h.move size dst
  have code := (move.image h.inputs.image).mapped (keyHashSmall size)
      (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨t, run, last, regs, body⟩ :=
    deleteCopy code (executable .findAndDelete (by decide +kernel)) args
      (by rw [mem]; exact h.locals.2.2.2) src dst
  rw [← pc] at run
  rw [mem] at body
  have frame := deleteCopy_frame dst body
  have big := localFrame frame
  refine ⟨t, (DeleteSteps.shift move).append run, big, last, regs,
    h.inputs.after big, h.saved.after frame, ?_, h.inputs.append h.result body size src dst⟩
  rw [List.length_append, lockSlice_length size src]
  exact h.locals.copied body dst

/-- No bytes are copied at offset zero. Both representations reach
comparison of the original complete pattern against the first opcode. -/
theorem DeleteLoop.first (h : DeleteLoop hash signature [] data r 0 0 0 s)
    (size : hash.length = 20) :
    ∃ t, DeleteSteps s t ∧ Framed s.mem t.mem deleteScratch 336 ∧
      t.pc = coreRV64FindAndDeleteBase + 198 ∧ DeleteRegs r t.regs (lockAt 0) 0 0 ∧
      DeleteView hash signature [] data r 0 t.mem := by
  simpa [lockSlice] using h.append (n := 0) size (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
