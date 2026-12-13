import BtcLean.Impl.ISA.RV64.GetOpAlloc
import BtcLean.Impl.ISA.RV64.GetOpFresh
import BtcLean.Impl.ISA.RV64.GetOpRuntime

/-!
  # The RV64 allocation and copy

  Compose the linked growth branch with the allocator's response
  and the linked reload and copy. Only the response is external.

  Checked claims:
  * A complete push exceeding capacity reaches the mapped operator new
    with the requested byte count.
  * Under the allocation contract, the reader reaches the old buffer
    test with the new copy and the original caller's live bytes outside
    the call slots intact.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {live readable writable : Word → Prop} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old : Word} {cap n : Nat}
  {m : Memory} {op : UInt8} {initial : Nat → Word}

/-- A reached growth branch obtains the requested allocation, reloads
the caller's operands and copies the source bytes present at the
allocation continuation before testing the old pointer. -/
theorem grow (runtime : Allocator respond live readable writable base w.sp old cap start)
    (path : Reaches start s) (links : Links live base w.sp m)
    (selected : Selected base vec src old w initial m op n cap s)
    (source : Span live src n) (large : cap < n) (bound : n < 2 ^ 31) :
    ∃ t ptr u, Through step (HeapCall base respond) start t ∧
      Heap.Preserved live w.sp 16 m t.mem ∧
      Heap.Fresh live readable writable old cap ptr n ∧
      Releases respond live base w.sp old cap t ptr n ∧
      Reaches t u ∧ Copied base vec src ptr w initial t.mem op n u := by
  obtain ⟨pc, r, heap⟩ := s
  obtain ⟨mem, held, opcode, size, branch⟩ := selected
  dsimp only at mem held opcode size branch
  subst heap
  rw [ite_eq_left large] at branch
  obtain ⟨atNew, srcEq, endEq, length⟩ := branch
  subst pc
  have safe : DisjointRead (r 2) 16 base coreRV64GetOp.size :=
    held.1.symm ▸ links.reader.apart
  obtain ⟨q, run, target, link, arg, writes, saved⟩ :=
    alloc links.reader.mapped links.aligned safe length bound
  have stack : q.regs 2 = w.sp := (saved 2 (by decide) (by decide)).trans held.1
  rw [held.1, held.2.2.1, held.2.2.2.1] at writes
  have frame : Framed m q.mem w.sp 16 := by rw [writes]; exact Heap.save_frame _ _ _ _
  have slots := Heap.save_words m w.sp w.dst vec
  rw [show Heap.save m w.sp w.dst vec = q.mem from writes.symm] at slots
  have writesLive := Heap.of_framed (live := live) frame
  have image := (links.after writesLive).alloc.mapped
  obtain ⟨⟨pc, a, out⟩, trace, resumed, pcEq, fresh, releaseOld⟩ :=
    runtime.call (path.trans run) target image stack link large bound arg
  obtain ⟨_, regs, keep⟩ := resumed
  dsimp only at pcEq regs keep fresh
  subst pc
  have restore : HeldAt vec w initial (put (put a 12 w.dst) 13 vec) := by
    simp (config := { decide := true }) (disch := decide) only [HeldAt, put_apply, regs,
      saved, ↓reduceIte, true_and]
    exact ⟨held.1, held.2.1, held.2.2.2.2⟩
  have kept := writesLive.respond keep
  have text := (links.after kept).reader
  have recover := Heap.reload links.stack keep slots
  obtain ⟨u, copy, done⟩ :=
    afterAlloc text.mapped (fresh.apart text.span) (fresh.apart source)
      bound (by omega) restore recover.1 recover.2
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using srcEq)
      (by simpa (disch := decide) only [regs, saved] using endEq)
      (by simpa (disch := decide) only [regs, saved] using size)
      (by simpa (disch := decide) only [regs, saved] using length) rfl
  exact ⟨_, a 10, u, trace, kept, fresh, releaseOld, copy, done⟩

end BtcLean.Impl.ISA.RV64.GetOp
