import BtcLean.Impl.ISA.RV64.GetOpBufferAccess
import BtcLean.Impl.ISA.RV64.GetOpAlloc
import BtcLean.Impl.ISA.RV64.GetOpFresh
import BtcLean.Impl.ISA.RV64.EvalSerialize

/-!
  # The checked allocation and payload copy in GetScriptOp

  Only the allocator response is external. The trace records the
  reached address, requested byte count, caller stack and return PC.

  Checked claims:
  * Both spills, both reloads and every copied byte use checked steps.
  * The fresh buffer avoids every live range and the old allocation.
  * Live reads outside the two spill slots survive the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {live : Word → Prop} {p : Permissions} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old : Word} {cap n : Nat}
  {m : Memory} {op : UInt8} {initial : Nat → Word}

/-- When the push exceeds capacity, the checked reader obtains a fresh
buffer from the linked allocator and fills it before testing the old pointer. -/
theorem checkedGrow (runtime : Allocator respond live p.readable p.writable base w.sp old cap start)
    (path : CheckedTrace p start s) (links : Links live base w.sp m)
    (access : BufferAccess p base w.sp vec)
    (selected : Selected base vec src old w initial m op n cap s)
    (source : Span live src n) (read : Span p.readable src n)
    (large : cap < n) (bound : n < 2 ^ 31) :
    ∃ t ptr u, Eval.Numeric.ViaNew p live respond (newPC base) (base + 318) w.sp
        (word n) ptr start t ∧
      Heap.Preserved live w.sp 16 m t.mem ∧
      Heap.Fresh live p.readable p.writable old cap ptr n ∧
      Releases respond live base w.sp old cap t ptr n ∧
      CheckedTrace p t u ∧ Copied base vec src ptr w initial t.mem op n u := by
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
    allocWithAccess (mode := some p) links.reader.mapped (Need.some.mpr access.text)
      (Need.some.mpr (by rw [held.1]; exact access.slots access.stack.2))
      links.aligned safe length bound
  have stack : q.regs 2 = w.sp := (saved 2 (by decide) (by decide)).trans held.1
  rw [held.1, held.2.2.1, held.2.2.2.1] at writes
  have frame : Framed m q.mem w.sp 16 := by rw [writes]; exact Heap.save_frame _ _ _ _
  have slots := Heap.save_words m w.sp w.dst vec
  rw [show Heap.save m w.sp w.dst vec = q.mem from writes.symm] at slots
  have writesLive := Heap.of_framed (live := live) frame
  have image := (links.after writesLive).alloc.mapped
  obtain ⟨⟨pc, a, out⟩, reply, resumed, fresh, releaseOld⟩ :=
    runtime q (CheckedTrace.reaches (path.trans run)) target image stack link n
      large bound arg
  have pcEq := resumed.1.trans link
  have regs := resumed.2.1
  have keep := resumed.2.2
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
    afterAllocWithAccess (mode := some p) text.mapped (Need.some.mpr access.text)
      (Need.some.mpr (access.slots access.stack.1)) (Need.some.mpr ⟨read, fresh.2.1⟩)
      (fresh.apart text.span) (fresh.apart source)
      bound (by omega) restore recover.1 recover.2
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using srcEq)
      (by simpa (disch := decide) only [regs, saved] using endEq)
      (by simpa (disch := decide) only [regs, saved] using size)
      (by simpa (disch := decide) only [regs, saved] using length) rfl
  refine ⟨_, a 10, u, ?_, kept, fresh, releaseOld, copy, done⟩
  exact ⟨q, _, path.trans run, target, by rw [target]; exact image,
    by rw [target]; exact access.new, stack, link, arg, reply, resumed, rfl, .refl⟩

end BtcLean.Impl.ISA.RV64.GetOp
