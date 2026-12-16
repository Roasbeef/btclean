import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteNext
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTestReach

/-!
  # Composition of the RV64 deletion loop

  Each step retains the execution from the original call, so that
  the final result refers to the same frame and signature object.

  Checked claims:
  * DeleteScan.retain checks a miss, a successful read and a full append.
  * DeleteScan.remove checks the unique match and next retained opcode.
  * DeleteScan.endScript consumes the last failed read.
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

/-- The script, machine state and retained bytes after a finite path
from the same invocation of FindAndDelete. -/
structure DeleteScan (hash signature kept : List UInt8) (data : Word)
    (idx removed site : Nat) (s t : State) : Prop where
  /-- This path contains only checked blocks and zero-count moves. -/
  steps : DeleteSteps s t
  /-- Both input objects and the caller's other memory are untouched. -/
  frame : Framed s.mem t.mem deleteScratch 336
  /-- Control is at the specified point in the linked routine. -/
  pc : t.pc = coreRV64FindAndDeleteBase + word site
  /-- The working registers track the retained bytes and the match count. -/
  regs : DeleteRegs s.regs t.regs (lockAt idx) kept.length removed
  /-- The temporary object contains exactly the retained bytes. -/
  view : DeleteView hash signature kept data s.regs idx t.mem
  /-- At the count test the reader has exhausted the entire program. -/
  tail : site = 536 → t.regs 18 = 0

private theorem advanceScan (step : DeleteSteps s t)
    (frame : Framed s.mem t.mem deleteScratch 336)
    (pc : t.pc = coreRV64FindAndDeleteBase + 282)
    (regs : Remaining s.regs t.regs idx kept.length removed)
    (view : DeleteView hash signature kept data s.regs idx t.mem)
    (size : hash.length = 20) (cursor : DeleteCursor idx) (lt : idx < 25)
    (width : n = if idx = 2 then 21 else 1) (src : idx + n ≤ 25) (dst : kept.length + n ≤ 25) :
    ∃ u, DeleteScan hash signature (kept ++ lockSlice hash idx n) data
      (idx + n) removed 198 s u := by
  obtain ⟨a, read, same, loop⟩ := view.next pc regs size cursor lt width (by omega)
  obtain ⟨u, copy, last, stop, state, result⟩ := loop.append size src dst
  rw [show kept.length + n = (kept ++ lockSlice hash idx n).length by
    rw [List.length_append, lockSlice_length size src]] at state
  exact ⟨u, (step.append read).trans copy, deleteFrames (deleteFrames frame same) last,
    stop, state, result, by simp⟩

/-- A failed comparison appends the complete token and reaches the
next comparison without changing the deletion count. -/
theorem DeleteScan.retain (h : DeleteScan hash signature kept data idx removed 198 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (cursor : DeleteCursor idx) (lt : idx < 25) (ne : ¬(idx = 2 ∧ signature = hash))
    (width : n = if idx = 2 then 21 else 1) (src : idx + n ≤ 25) (dst : kept.length + n ≤ 25) :
    ∃ u, DeleteScan hash signature (kept ++ lockSlice hash idx n) data
      (idx + n) removed 198 s u := by
  obtain ⟨a, path, pc, regs, mem⟩ := h.view.miss h.pc h.regs size bound cursor ne
  exact advanceScan (h.steps.append path) (mem.symm ▸ h.frame) pc regs (mem.symm ▸ h.view)
    size cursor lt width src dst

/-- Matching the pushed commitment removes its 21 bytes and retains
the following EQUALVERIFY, advancing to CHECKSIG with one deletion. -/
theorem DeleteScan.remove (h : DeleteScan hash hash kept data 2 0 198 s t)
    (size : hash.length = 20) (fit : kept.length ≤ 24) :
    ∃ u, DeleteScan hash hash (kept ++ lockSlice hash 23 1) data 24 1 198 s u := by
  obtain ⟨a, path, pc, regs, frame, view⟩ := h.view.hit h.pc h.regs size (by omega)
  exact advanceScan (n := 1) (h.steps.append path) (deleteFrames h.frame frame) pc regs view
    size (by simp [DeleteCursor]) (by decide) rfl (by decide) (by omega)

/-- The final comparison and exhausted read reach the count branch
without changing the result or touching memory above the scan frame. -/
theorem DeleteScan.endScript (h : DeleteScan hash signature kept data 25 removed 198 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (fit : kept.length ≤ 25) :
    ∃ u, DeleteScan hash signature kept data 25 removed 536 s u := by
  obtain ⟨a, path, pc, regs, mem⟩ :=
    h.view.miss h.pc h.regs size bound (by simp [DeleteCursor]) (by simp)
  have view : DeleteView hash signature kept data s.regs 25 a.mem := mem.symm ▸ h.view
  obtain ⟨u, run, same, last, state, done⟩ := view.finish pc regs size fit
  rw [mem] at same
  exact ⟨u, (h.steps.append path).append run, deleteFrames h.frame same, last, state.1, done,
    fun _ => state.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
