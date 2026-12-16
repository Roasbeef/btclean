import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteOutput

/-!
  # Joining the two RV64 deletion outcomes

  A zero count bypasses assignment. A single match takes the final
  move and inline assignment. Both paths reach the same return site.

  Checked claims:
  * DeleteScan.keepOriginal reaches the epilogue with 25 input bytes.
  * DeleteScan.publish reaches it with the four retained opcodes.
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


open BtcLean.Script (payToPubKeyHashScript)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All facts needed by the epilogue follow from the actual scan
and its final branch, starting at the original callee entry. -/
structure DeleteReady (hash kept : List UInt8) (removed : Nat) (s t : State) : Prop where
  /-- The path starts at the same invocation as the comparison loop. -/
  steps : DeleteSteps s t
  /-- Both branches reach the guard check. -/
  pc : t.pc = coreRV64FindAndDeleteBase + 772
  /-- The guarded register file holds the deletion count. -/
  regs : CountRegs s.regs t.regs removed
  /-- All saved registers can be restored. -/
  saved : DeleteSaved s.regs t.mem
  /-- The linked program and guard cell remain available. -/
  image : ImageAt hash t.mem
  /-- The caller's inline object contains the exact resulting script. -/
  output : DeleteOutput kept s.mem t.mem

/-- No match leaves the entire 25-byte program at its original
address and requires no assignment before the epilogue. -/
theorem DeleteScan.keepOriginal
    (h : DeleteScan hash signature (payToPubKeyHashScript hash) data 25 0 536 s t)
    (size : hash.length = 20) :
    ∃ u, DeleteReady hash (payToPubKeyHashScript hash) 0 s u := by
  have input := h.view.inputs
  have code := input.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  have start : t.pc = coreRV64FindAndDeleteBase + 536 := h.pc
  have regs := h.regs
  rw [Spend.keyHashLength size] at regs
  obtain ⟨u, path, pc, args, mem⟩ :=
    deleteUnchanged code (executable .findAndDelete (by decide +kernel)) regs
  rw [← start] at path
  refine ⟨u, h.steps.append path, pc, args, mem.symm ▸ h.view.saved, input.image.trace path, ?_⟩
  rw [mem]
  refine ⟨fun _ _ gap _ => h.frame _ _ gap, ?_, ?_⟩
  · rw [Spend.keyHashLength size]
    exact input.length
  rw [Spend.keyHashLength size, Spend.keyHashEncoding size]
  exact input.code

/-- A match reaches the same epilogue after the checked terminal
move, length update and assignment into the original object. -/
theorem DeleteScan.publish (h : DeleteScan hash hash [118, 169, 136, 172] data 25 1 536 s t)
    (size : hash.length = 20) :
    ∃ u, DeleteReady hash [118, 169, 136, 172] 1 s u := by
  obtain ⟨a, move, pc, regs, mem⟩ := h.terminal size
  have input := h.view.inputs
  have image : ImageAt hash a.mem := mem.symm ▸ input.image
  have code := image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨b, first, next, count, obj, len, changed⟩ :=
    deleteRecount code ex regs (by rw [mem]; exact h.view.locals.2.2.2)
  rw [← pc] at first
  have old : readLE b.mem (checkFrame + 84) 4 = 25 := by
    rw [changed, mem, deleteCount_frame _ _ _ _ (away (by decide)), input.length]
  obtain ⟨u, last, join, args, written⟩ :=
    deletePublish (first.mapped code ex.2) ex count obj len old
  rw [← next] at last
  rw [changed, mem] at written
  have run : CheckedTrace permissions a u := first.trans last
  exact ⟨u, (h.steps.trans move).append run, join, args,
    written.symm ▸ h.view.saved.publish, image.trace run,
    written.symm ▸ DeleteOutput.shortened h.frame h.view.result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
