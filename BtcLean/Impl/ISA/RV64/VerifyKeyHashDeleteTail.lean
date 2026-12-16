import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCountTest

/-!
  # Zero-length final insertion in RV64 FindAndDelete

  The linked memmove receives a zero byte count and two identical
  addresses. Its ABI result reaches the caller's inline size branch.

  Checked claims:
  * DeleteScan.terminal runs the last checked call with unchanged memory.
  * deleteRecount rewrites four as the count and skips the copy loop.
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


open VerifySequenceFixture (writable)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The empty suffix makes a checked call through the resolved
memmove trampoline and returns without changing the result. -/
theorem DeleteScan.terminal (h : DeleteScan hash hash [118, 169, 136, 172] data 25 1 536 s t)
    (size : hash.length = 20) :
    ∃ u, DeleteSteps t u ∧ u.pc = coreRV64FindAndDeleteBase + 592 ∧
      TailRegs s.regs u.regs ∧ u.mem = t.mem := by
  have image := h.view.inputs.image
  obtain ⟨a, path, pc, link, regs, dst, src, count, mem⟩ :=
    deleteTail (image.mapped size (imageIndex coreRV64FindAndDeleteBase)
      rfl (by decide +kernel)) (executable .findAndDelete (by decide +kernel))
      h.regs (h.tail rfl)
  have start : t.pc = coreRV64FindAndDeleteBase + 536 := h.pc
  rw [← start] at path
  obtain ⟨u, call, here, same, frame⟩ :=
    zeroMove ((image.trace path).move size) pc link (by decide) regs.1.1 (by decide)
      src dst count (access (by decide)) ⟨Nat.mod_one _, writable (by decide) (by decide)⟩
  refine ⟨u, Relation.ReflTransGen.single (.inr ⟨_, _, _, .inr rfl, call.prepend path⟩),
    here, ?_, same.trans mem⟩
  simpa (disch := decide) only [TailRegs, CountRegs, frame] using regs

omit supplied in
/-- Both source cursors point to the end of the script. The size
update writes four and the byte copy is bypassed. -/
theorem deleteRecount
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : TailRegs r q) (count : readLE m (deleteFrame + 100) 4 = 4) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 592, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 624 ∧ CountRegs r t.regs 1 ∧
      t.regs 24 = checkFrame + 56 ∧ t.regs 18 = 4 ∧ t.mem = deleteCount m 4) := by
  obtain ⟨⟨top, gp, tp, found⟩, pos, tail, stop, obj⟩ := regs
  rv_window mapped ex
  rw [top, count, tail]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  rw [pos, stop]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, found⟩, obj, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
