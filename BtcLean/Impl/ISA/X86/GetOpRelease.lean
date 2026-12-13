import BtcLean.Impl.ISA.X86.GetOpAlloc
import BtcLean.Impl.ISA.X86.GetOpInstall
import BtcLean.Impl.ISA.X86.GetOpRuntime

/-!
  # Releasing the old x86-64 buffer

  The old pointer test follows the byte copy. A non-null pointer
  requires the mapped sized delete and the caller's release contract.
  That contract concerns the bytes at the new pointer, independently
  of which bytes the reader copied there.

  Checked claims:
  * The null path skips the helper. The non-null path reaches it with
    the old pointer and capacity and resumes at its return offset.
  * Both paths reach the header update and preserve every copied byte
    and each live read outside the call slots.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {live readable writable : Word → Prop} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fresh fs : Word} {cap n : Nat}
  {op : UInt8}

/-- After copying into a fresh allocation, a null old pointer or a
contracted sized delete leads to the header update with the same bytes
in the fresh allocation. -/
theorem releaseOld (runtime : Releases respond live base w.sp old cap start fresh n)
    (path : Reaches start s) (links : Links live base w.sp s.mem)
    (copy : Copied base vec src fresh fs w start.mem op n s)
    (buffer : Heap.Fresh live readable writable old cap fresh n)
    (header : Output.Header s.mem vec old old (old + word cap)) :
    ∃ u, Through step (HeapCall base respond) start u ∧
      Prepared base vec fresh fs w u.mem op n u ∧
      Heap.Preserved live (w.sp - 8) 24 s.mem u.mem ∧
      ∀ i, i < n → u.mem (fresh + word i) = s.mem (fresh + word i) := by
  by_cases null : old = 0
  · obtain ⟨u, direct, ready⟩ :=
      skipRelease s copy links.reader.mapped (header.1.trans null)
    have same := ready.2.1
    refine ⟨u, Through.native (path.trans direct), ?_, ?_, ?_⟩
    · rw [same]
      exact ready
    · rw [same]
      exact fun _ _ _ _ => rfl
    · rw [same]
      exact fun _ _ => rfl
  obtain ⟨pc, r, f, heap, seg⟩ := s
  obtain ⟨atTest, held, segment, opcode, size, length, data, _⟩ := copy
  dsimp only at atTest held segment opcode size length data links header ⊢
  subst pc seg
  have safe : DisjointRead (r 4) 16 base coreAMD64GetOp.size :=
    held.1.symm ▸ Heap.spills links.reader.apart
  have ptr : readLE heap (r 3) 8 = old := by rw [held.2.2.2]; exact header.1
  have limit : readLE heap (r 3 + 16) 8 = old + word cap := by
    rw [held.2.2.2]
    exact header.2.2
  obtain ⟨q, run, target, stack, arg, count, segment, writes, saved⟩ :=
    release (fs := fs) f links.reader.mapped safe ptr null limit
  rw [held.1] at stack writes
  rw [data, length] at writes
  have frame : Framed heap q.mem (w.sp - 8) 24 := by rw [writes]; exact Heap.push_frame _ _ _ _ _
  have words := Heap.push_words heap w.sp (word n) fresh (base + 479)
  rw [show Heap.push heap w.sp (word n) fresh (base + 479) = q.mem
    from writes.symm] at words
  have link : readLE q.mem (q.regs 4) 8 = base + 479 := by rw [stack]; exact words.1
  have slots := words.2
  have writesLive := Heap.of_framed (live := live) frame
  have image := (links.after writesLive).release.mapped
  obtain ⟨⟨pc, a, fl, out, seg⟩, trace, resumed, pcEq, intact⟩ :=
    runtime.call (path.trans run) null target image stack link arg count
  obtain ⟨_, top, fsEq, regs, keep⟩ := resumed
  dsimp only at pcEq top fsEq regs keep intact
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
  obtain ⟨u, resume, ready⟩ :=
    afterRelease (fs := fs) fl text.mapped restore
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using size)
      recover.1 recover.2
  have same := ready.2.1
  refine ⟨u, trace.trans (Through.native resume), ?_⟩
  rw [same]
  refine ⟨ready, kept, fun i hi => (intact i hi).trans ?_⟩
  exact frame.byte (buffer.apart links.slots).flip hi

end BtcLean.Impl.ISA.X86.GetOp
