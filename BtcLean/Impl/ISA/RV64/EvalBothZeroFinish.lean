import BtcLean.Impl.ISA.RV64.EvalBothZeroGrowth

/-!
  # Returning the RV64 stack when the reader never allocated

  The caller has already passed the stack limit test. The cursor
  reaches the end of the script and both work vectors are null.
  The epilogue can return without a reader deletion.

  Checked claims:
  * The success path restores the caller and writes the optional status.
  * All occupied headers and their payloads survive the write.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base bias fn sp guard canary data stop array : Word}
  {r : Nat → Word} {m heap : Memory} {s t : State} {program : List UInt8}
  {items : Items} {count j : Nat}

/-- Clearing the status preserves the caller and the entire occupied
stack, including any null slots and their relative positions. -/
theorem publishedClear
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (prior : CopiedReads live r sp m heap)
    (fits : items.length ≤ count)
    (header : Output.Header heap (r 10) array (array + word (24 * items.length))
      (array + word (24 * count)))
    (entries : Entries p live heap array count items)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (out : t.mem = clearError (r 16) heap) :
    Published p live r sp array count items m t := by
  obtain ⟨contents, owned, slots⟩ := entries
  refine ⟨pc, abi, ok, fits, ?_, ⟨?_, owned, slots⟩, ?_⟩
  · rw [out]
    exact header.after fun i hi => clearError_read fun nz =>
      (copy.reserved.status nz).2.field i 8 hi
  · rw [out]
    refine contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_)
    · intro i k fit
      have bound := fit.trans (Nat.mul_le_mul_left 24 fits)
      exact clearError_read fun nz =>
        (slots.apart (StackItems.prior _ (copy.reserved.status nz).1)).flip.field i k bound
    exact fun _ _ _ gap => clearError_read fun nz => gap _ _ (copy.reserved.status nz).1
  rw [out]
  intro a k span child parent obj
  apply Numeric.sameClear
  intro i hi
  have fit : i + 1 ≤ k := hi
  have same := prior _ _ (span.field i 1 fit) (child.field i 1 fit)
    (parent.field i 1 fit) (obj.field i 1 fit)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- A balanced interpreter with a null reader and an exhausted
cursor returns success from the linked epilogue without a release. -/
theorem finishNullReader
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (site : s.pc = bias + coreRV64EvalScriptBase + 508)
    (state : Registers r sp stop j s.regs) (limit : j < 10000)
    (frame : Stable p live (bias + coreRV64EvalScriptBase) sp guard canary r m s.mem)
    (fits : items.length ≤ count)
    (header : Output.Header s.mem (r 10) array (array + word (24 * items.length))
      (array + word (24 * count)))
    (entries : Entries p live s.mem array count items)
    (empty : readLE s.mem (sp + 312) 8 = 0)
    (cur : readLE s.mem (sp + 208) 8 = stop)
    (images : Images p live m s.mem)
    (src : Source p live sp stop r m stop []) :
    Returns p s (Published p live r sp array count items m) := by
  obtain ⟨pc, rs, heap⟩ := s
  dsimp only at site state frame header entries empty cur images
  subst pc
  have prog := setup.prog
  have image := images prog.ready.text prog.ready.exec setup.copy.reserved.image
  obtain ⟨⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := state
  obtain ⟨regs, trace, _, _, keep⟩ :=
    advancePush (r := rs) (suffix := []) image prog.ready.exec (top.symm ▸ prog.access)
      (top.symm ▸ prog.aligned) (fun _ _ => rfl) active idx limit
      (top.symm ▸ frame.depth) (by rw [top, cur, last]; exact src.after frame.prior)
  obtain ⟨saved, save, words⟩ := frame.saved
  have exit : ExitFrame p saved heap (bias + coreRV64EvalScriptBase) sp guard canary r :=
    ⟨image, prog.ready.exec, prog.access, prog.aligned, prog.stack, prog.link,
      frame.check, save, words, prog.outputs.2.2, frame.alt, frame.last, empty⟩
  obtain ⟨before, t, path, ret, step, link, restored, ok, same⟩ :=
    returns_success (regs := regs) exit ((keep _ (by decide)).trans top)
      ((keep _ (by decide)).trans gp) ((keep _ (by decide)).trans tp)
      ((keep _ (by decide)).trans err)
  exact ⟨before, t, trace.trans path, ret, step,
    publishedClear setup.copy frame.prior fits header entries link restored ok same⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
