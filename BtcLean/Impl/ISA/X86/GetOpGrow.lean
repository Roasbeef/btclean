import BtcLean.Impl.ISA.X86.GetOpAlloc
import BtcLean.Impl.ISA.X86.GetOpFresh
import BtcLean.Impl.ISA.X86.GetOpRuntime

/-!
  # The x86-64 allocation and copy

  Compose the linked growth branch with the allocator's response
  and the linked reload and copy. Only the response is external.

  Checked claims:
  * A complete push exceeding capacity reaches the mapped operator new
    with the requested byte count.
  * Under the allocation contract, the reader reaches the old buffer
    test with the new copy and the original caller's live bytes outside
    the call slots intact.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {live readable writable : Word → Prop} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fs : Word} {cap n : Nat}
  {m : Memory} {op : UInt8}

/-- A reached growth branch obtains the requested allocation, reloads
the caller's operands and copies the source bytes present at the
allocation continuation before testing the old pointer. -/
theorem grow (runtime : Allocator respond live readable writable base w.sp old cap start)
    (path : Reaches start s) (links : Links live base w.sp m)
    (selected : Selected base vec src old fs w m op n cap s)
    (source : Span live src n) (large : cap < n) (bound : n < 2 ^ 31) :
    ∃ t ptr u, Through step (HeapCall base respond) start t ∧
      Heap.Preserved live (w.sp - 8) 24 m t.mem ∧
      Heap.Fresh live readable writable old cap ptr n ∧
      Releases respond live base w.sp old cap t ptr n ∧
      Reaches t u ∧ Copied base vec src ptr fs w t.mem op n u := by
  obtain ⟨pc, r, f, heap, seg⟩ := s
  obtain ⟨mem, held, fsEq, opcode, size, branch⟩ := selected
  dsimp only at mem held fsEq opcode size branch
  subst heap seg
  rw [ite_eq_left large] at branch
  obtain ⟨atNew, srcEq, endEq, length, count⟩ := branch
  subst pc
  have safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size :=
    held.1.symm ▸ Heap.spills links.reader.apart
  obtain ⟨q, run, target, stack, arg, segment, writes, saved⟩ :=
    alloc (fs := fs) f links.reader.mapped safe count length bound
  rw [held.1] at stack writes
  rw [endEq, length] at writes
  have frame : Framed m q.mem (w.sp - 8) 24 := by rw [writes]; exact Heap.push_frame _ _ _ _ _
  have words := Heap.push_words m w.sp (word n) (src + word n) (base + 409)
  rw [show Heap.push m w.sp (word n) (src + word n) (base + 409) = q.mem
    from writes.symm] at words
  have link : readLE q.mem (q.regs 4) 8 = base + 409 := by rw [stack]; exact words.1
  have slots := words.2
  have writesLive := Heap.of_framed (live := live) frame
  have image := (links.after writesLive).alloc.mapped
  obtain ⟨⟨pc, a, fl, out, seg⟩, trace, resumed, pcEq, fresh, releaseOld⟩ :=
    runtime.call (path.trans run) target image stack link large bound arg
  obtain ⟨_, top, fsEq, regs, keep⟩ := resumed
  dsimp only at pcEq top fsEq regs keep fresh
  subst pc
  rw [segment] at fsEq
  subst seg
  rw [stack, BitVec.sub_add_cancel] at top
  have restore : HeldAt vec w a := by
    simp (disch := decide) only [HeldAt, top, regs, saved]
    exact ⟨trivial, held.2⟩
  have kept := writesLive.respond keep
  have text := (links.after kept).reader
  have recover := Heap.reload links.stack keep slots
  obtain ⟨u, copy, done⟩ :=
    afterAlloc (fs := fs) fl text.mapped (fresh.apart text.span) (fresh.apart source)
      bound (by omega) restore recover.1 recover.2
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using srcEq)
      (by simpa (disch := decide) only [regs, saved] using size)
      rfl
  exact ⟨_, a 0, u, trace, kept, fresh, releaseOld, copy, done⟩

end BtcLean.Impl.ISA.X86.GetOp
