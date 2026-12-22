import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopTail

/-!
  # Pop an allocated vector through the linked Core helper

  This proof starts at the actual popstack entry and follows the
  tail call to sized delete. The last vector describes the argument.
  The verification applies to any of the nonempty allocated slots.

  Checked claims:
  * The original capacity, return link, register frame and updated end survive deletion.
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
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The guard pointer and guard value suffice for popstack to release
the owned allocation and restore the caller after a sized deletion. -/
theorem popAllocatedWith {first slot link : Word} {n : Nat}
    (image : ImageAt hash t.mem) (size : hash.length = 20)
    (cellRead : readLE t.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028)
    (keyRead : readLE t.mem 0x6028 8 = 0xc0ffee)
    (entry : t.pc = coreRV64PopStackBase)
    (ra : t.regs 1 = link) (even : link &&& ~~~1 = link)
    (top : t.regs 2 = child sp) (arg : t.regs 10 = sp + 56)
    (start : readLE t.mem (sp + 56) 8 = first)
    (last : readLE t.mem (sp + 64) 8 = slot + 24) (more : first ≠ slot + 24)
    (read : Span permissions.readable slot 24) (aligned : slot.toNat % 8 = 0)
    (below : DisjointRead popFrame 48 slot 24) (above : DisjointRead (sp + 64) 8 slot 24)
    (item : readLE t.mem slot 8 = ptr) (nz : ptr ≠ 0)
    (cap : readLE t.mem (slot + 16) 8 = ptr + word n) :
    ∃ u, DeleteAt ptr n link t u ∧ u.pc = link ∧ u.regs 8 = t.regs 8 ∧
      DepthRegs t.regs u.regs ∧ u.mem = store64 (popSave t.mem t.regs) (sp + 64) slot := by
  have loaded := fun {m : Memory} (h : ImageAt hash m) =>
    h.mapped size (imageIndex coreRV64PopStackBase) rfl (by decide)
  have exec := executable .popStack (by decide)
  obtain ⟨a, path, atA, frame, vec, cell, endAt, untouched, saved⟩ :=
    savePop (loaded image) exec top arg cellRead keyRead start last more
  rw [← entry] at path
  have addr : readLE a.mem slot 8 = ptr := by
    rw [saved]
    exact (popSave_frame _ _ _ _ (by simpa using below.field 0 8 (by decide))).trans item
  obtain ⟨b, moved, atB, base, keep, mem⟩ :=
    popNonzero (loaded (image.trace path)) exec vec endAt
      ⟨aligned, by simpa using read.field 0 8 (by decide)⟩ addr nz
  rw [← atA] at moved
  have whole := path.trans moved
  rw [saved] at mem
  have bound : readLE b.mem (slot + 16) 8 = ptr + word n := by
    erw [mem, (above.field 16 8 (by decide)).read_store]
    exact (popSave_frame _ _ _ _ (below.field 16 8 (by decide))).trans cap
  have guard : readLE b.mem 0x6028 8 = 0xc0ffee := by
    rw [mem, DisjointRead.read_store (away (by decide))]
    exact (popSave_frame _ _ _ _ (away (by decide))).trans keyRead
  obtain ⟨call, tail, pc, back, stack, data, count, bit, regs, same⟩ :=
    popTail (q := t.regs) (loaded (image.trace whole)) exec ((keep 2 (by decide)).trans frame)
      base ((keep 13 (by decide)).trans cell) ((keep 14 (by decide)).trans endAt) guard
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide)) bound
      (mem.symm ▸ popSaved _ _ _) top (by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        exact (keep j (by simp; omega)).trans (untouched j (by simp; omega)))
  rw [← atB] at tail
  have ret := back.trans ra
  exact ⟨_, image.deleteAt (length := n) size (whole.trans tail) pc ret even stack
    data nz count, ret, bit, regs, same.trans mem⟩

/-- An allocated final vector is removed by the loaded helper and
released at its actual capacity. The pool responds at the original
caller link, leaving the stack end and the four spills in memory. -/
theorem popAllocated {first slot link : Word} {n : Nat}
    (image : ImageAt hash t.mem) (size : hash.length = 20) (caller : Caller r t.mem)
    (entry : t.pc = coreRV64PopStackBase)
    (ra : t.regs 1 = link) (even : link &&& ~~~1 = link)
    (top : t.regs 2 = child sp) (arg : t.regs 10 = sp + 56)
    (start : readLE t.mem (sp + 56) 8 = first)
    (last : readLE t.mem (sp + 64) 8 = slot + 24) (more : first ≠ slot + 24)
    (read : Span permissions.readable slot 24) (aligned : slot.toNat % 8 = 0)
    (below : DisjointRead popFrame 48 slot 24) (above : DisjointRead (sp + 64) 8 slot 24)
    (item : readLE t.mem slot 8 = ptr) (nz : ptr ≠ 0)
    (cap : readLE t.mem (slot + 16) 8 = ptr + word n) :
    ∃ u, DeleteAt ptr n link t u ∧ u.pc = link ∧ u.regs 8 = t.regs 8 ∧
      DepthRegs t.regs u.regs ∧ u.mem = store64 (popSave t.mem t.regs) (sp + 64) slot := by
  exact popAllocatedWith image size caller.cell caller.key entry ra even top arg start last
    more read aligned below above item nz cap

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
