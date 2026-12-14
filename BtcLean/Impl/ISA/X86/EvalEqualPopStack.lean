import BtcLean.Impl.ISA.X86.EvalEqualPopDelete
import BtcLean.Impl.ISA.X86.EvalEqualPopMemory

/-!
  # Linked x86-64 popstack with a one-byte top

  The nonnull payload goes through the canary-checked tail call.
  Its caller link is outside the 40-byte frame.

  Checked claims:
  * `popStack` reaches sized delete with the original caller's stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

/-- An occupied third slot holding one byte takes the checked tail call.
The occupied end is now two slots and the caller's stack object and base
pointer are restored before sized delete starts. -/
theorem popStack {low ptr : Word}
    (code : Mapped coreAMD64PopStackBase coreAMD64PopStack m)
    (ex : UserSpan p.executable coreAMD64PopStackBase coreAMD64PopStack.size)
    (top : r 4 = low + 40) (rbx : r 3 = stack) (arg : r 7 = stack)
    (head : Output.Header m stack array (array + 72#64) (array + 96#64))
    (item : Output.Header m (array + 48#64) ptr (ptr + 1) (ptr + 1)) (nonnull : ptr ≠ 0)
    (write : UserSpan p.writable low 40) (load : UserSpan p.readable low 40)
    (save : UserSpan p.writable stack 24) (read : UserSpan p.readable stack 24)
    (slots : UserSpan p.readable array 96) (guard : UserSpan p.readable (fs + 40) 8)
    (gap : DisjointRead low 40 stack 24) (away : DisjointRead low 40 (fs + 40) 8)
    (slot : DisjointRead low 40 array 96) (tls : DisjointRead stack 24 (fs + 40) 8)
    (other : DisjointRead stack 24 array 96) :
    CheckedArrives p ⟨coreAMD64PopStackBase + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64SizedDeleteBase ∧ t.fsBase = fs ∧
      t.mem = afterPop m low (r 5) stack (readLE m (fs + 40) 8) array ∧
      t.regs 4 = low + 40 ∧ t.regs 3 = stack ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = ptr ∧ t.regs 6 = 1 := by
  obtain ⟨start, body, path, pc, thread, atLow, keep, input, saved⟩ :=
    popSave (f := f) code ex top rbx arg write guard away
  have held := head.after (out := body.mem) fun i hi => by
    rw [saved]
    exact popSavesRead (gap.field i 8 hi)
  have call := popEnd (r := body.regs) (f := body.flags) (fs := body.fsBase)
    (Eval.preserve path code ex) ex input held read save
  rw [← pc] at call
  obtain ⟨tail, past, edge, same, atLow', still, previous, updated⟩ := call.2
  rw [saved] at updated
  obtain ⟨canary, savedStack, savedBase⟩ :=
    afterPopSaved gap.flip m (r 5) (readLE m (fs + 40) 8) array
  have first := item.1
  have limit := item.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at limit
  have endSlot := other.storeField 8 8 (by decide)
  have remove := popDelete (r := tail.regs) (f := tail.flags) (fs := tail.fsBase)
    (Eval.preserve past (Eval.preserve path code ex) ex) ex (atLow'.trans atLow) previous
    (ptr := ptr) (stack := stack) (bp := r 5)
    (by rw [updated]; exact (afterPopRead (slot.field 48 8 (by decide))
      (endSlot.field 48 8 (by decide))).trans first)
    (by rw [updated]; exact (afterPopRead (slot.field 64 8 (by decide))
      (endSlot.field 64 8 (by decide))).trans limit)
    nonnull (by
      rw [updated, same, thread]
      exact canary.trans (afterPopRead away (tls.storeField 8 8 (by decide))).symm)
    (by rw [updated]; exact savedStack) (by rw [updated]; exact savedBase)
    slots load (by rw [same, thread]; exact guard)
  rw [← edge] at remove
  obtain ⟨endAt, run, target, final, heap, restored, leave, bp, live, ptrAt, len⟩ := remove.2
  exact ⟨start, endAt, path.trans (past.trans run), target, final.trans (same.trans thread),
    heap.trans updated, restored, leave, bp, live.trans (still.trans keep), ptrAt, len⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
