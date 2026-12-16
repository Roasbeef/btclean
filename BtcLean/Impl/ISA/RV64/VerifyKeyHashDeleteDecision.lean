import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteConsume

/-!
  # The exact cursor supplied to the next script read

  The ordinary branch leaves the cursor alone. When the full pattern
  matches, the cursor skips only the direct push of the committed hash.

  Checked claims:
  * A mismatch reaches the reader without changing the count or cursor.
  * The unique matching case reaches it at offset 23 with one deletion.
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

/-- Skipping the committed push changes the iterator from the length
byte at offset two to the opcode at offset 23, leaving the output alone. -/
theorem DeleteView.skip (h : DeleteView hash signature kept data r 2 m)
    (fit : kept.length ≤ 25) :
    DeleteView hash signature kept data r 23 (skipHash m) := by
  have frame := skipHash_frame m
  have low : Framed m (skipHash m) deleteFrame 104 :=
    fun _ _ gap => frame _ _ (gap.storeField 64 8 (by decide))
  have apart : DisjointRead (deleteFrame + 64) 8 (resultAt 0) kept.length := by
    apply away
    rw [resultAt_toNat (by decide), show (deleteFrame + 64).toNat = 29904 from rfl]
    omega
  refine ⟨h.inputs.after (localFrame low), h.saved.after low, ?_,
    h.result.after fun _ hi => frame.byte apart hi⟩
  obtain ⟨a, b, _, c⟩ := h.locals
  exact ⟨(frame _ _ (away (by decide))).trans a, (frame _ _ (away (by decide))).trans b,
    Scan.read_eight _ _ _, (frame _ _ (away (by decide))).trans c⟩

/-- A mismatch takes the read branch at the same cursor with the
same local result and deletion count. -/
theorem DeleteView.miss (view : DeleteView hash signature kept data r idx s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 198)
    (regs : DeleteRegs r s.regs (lockAt idx) kept.length removed)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (cursor : DeleteCursor idx)
    (ne : ¬(idx = 2 ∧ signature = hash)) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 282 ∧ Remaining r t.regs idx kept.length removed ∧
      t.mem = s.mem) := by
  obtain ⟨t, path, result, saved, mem⟩ := view.test site regs size bound cursor
  rw [Tested, ite_eq_right ne] at result
  exact ⟨t, path, result, saved, mem⟩

/-- Comparing the hash push to itself increments the count once
and skips all 21 bytes before invoking the opcode reader. -/
theorem DeleteView.hit (view : DeleteView hash hash kept data r 2 s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 198)
    (regs : DeleteRegs r s.regs (lockAt 2) kept.length 0)
    (size : hash.length = 20) (fit : kept.length ≤ 25) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 282 ∧ Remaining r t.regs 23 kept.length 1 ∧
      Framed s.mem t.mem deleteScratch 336 ∧ DeleteView hash hash kept data r 23 t.mem) := by
  obtain ⟨u, path, result, saved, mem⟩ :=
    view.test site regs size (by omega) (by simp [DeleteCursor])
  rw [Tested, ite_eq_left ⟨rfl, rfl⟩] at result
  have code := (view.inputs.image.trace path).mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨t, run, pc, next, heap⟩ :=
    consumeHash code (executable .findAndDelete (by decide +kernel)) saved
      result.2.1 result.2.2.1 result.2.2.2
  rw [← result.1] at run
  rw [mem] at heap
  refine ⟨t, path.trans run, pc, next, ?_, heap.symm ▸ view.skip fit⟩
  rw [heap]
  exact localFrame fun _ _ gap => skipHash_frame _ _ _ (gap.storeField 64 8 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
