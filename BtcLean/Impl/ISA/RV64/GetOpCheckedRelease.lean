import BtcLean.Impl.ISA.RV64.GetOpAlloc
import BtcLean.Impl.ISA.RV64.GetOpInstall
import BtcLean.Impl.ISA.RV64.GetOpBufferAccess

/-!
  # Checked release of the old RV64 reader buffer

  The old pointer test follows the byte copy. A non-null pointer
  requires the mapped sized delete and the caller's release contract.
  That contract concerns the bytes at the new pointer, independently
  of which bytes the reader copied there.

  Checked claims:
  * The checked null path skips the helper. The non-null path reaches it with
    the old pointer and capacity and resumes at its return offset.
  * Both paths reach the header update and preserve every copied byte
    and each live read outside the call slots.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fresh : Word} {cap n : Nat}
  {op : UInt8} {initial : Nat → Word}

/-- A null pointer needs no call. Otherwise the reader reaches the linked
sized delete with both arguments and resumes with the copied bytes intact. -/
def ViaRelease (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (base sp old : Word) (cap : Nat) (fresh : Word) (n : Nat) (s t : State) : Prop :=
  if old = 0 then CheckedTrace p s t else
    ∃ call back, CheckedTrace p s call ∧ call.pc = deletePC base ∧
      Text.Mapped call.pc coreRV64SizedDelete call.mem ∧
      TextAccess p call.pc coreRV64SizedDelete.size ∧ call.regs 2 = sp ∧
      call.regs 1 = base + 370 ∧ call.regs 10 = old ∧ call.regs 11 = word cap ∧
      respond call = some back ∧ Resumes live call back ∧
      (∀ i, i < n → back.mem (fresh + word i) = call.mem (fresh + word i)) ∧
      CheckedTrace p back t

/-- A checked continuation adds no external calls to the release path. -/
theorem ViaRelease.append {t u : State} {sp : Word}
    (path : ViaRelease p live respond base sp old cap fresh n s t)
    (rest : CheckedTrace p t u) : ViaRelease p live respond base sp old cap fresh n s u := by
  unfold ViaRelease at *
  by_cases null : old = 0
  · rw [ite_eq_left null] at path ⊢
    exact path.trans rest
  rw [ite_eq_right null] at path ⊢
  obtain ⟨call, back, first, pc, text, ex, top, link, ptr, len, reply, kept, data, last⟩ := path
  exact ⟨call, back, first, pc, text, ex, top, link, ptr, len, reply, kept, data, last.trans rest⟩

/-- After copying into a fresh allocation, a null old pointer or a
contracted sized delete leads to the header update with the same bytes
in the fresh allocation. -/
theorem checkedReleaseOld (runtime : Releases respond live base w.sp old cap start fresh n)
    (path : CheckedTrace p start s) (links : Links live base w.sp s.mem)
    (access : BufferAccess p base w.sp vec)
    (copy : Copied base vec src fresh w initial start.mem op n s)
    (buffer : Heap.Fresh live p.readable p.writable old cap fresh n)
    (header : Output.Header s.mem vec old old (old + word cap)) :
    ∃ u, ViaRelease p live respond base w.sp old cap fresh n start u ∧
      Prepared base vec fresh w initial u.mem op n u ∧
      Heap.Preserved live w.sp 16 s.mem u.mem ∧
      ∀ i, i < n → u.mem (fresh + word i) = s.mem (fresh + word i) := by
  by_cases null : old = 0
  · obtain ⟨u, direct, ready⟩ :=
      skipReleaseWithAccess (mode := some p) s (Need.some.mpr access.text)
        (Need.some.mpr access.limits.1) copy links.reader.mapped (header.1.trans null)
    have same := ready.2.1
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · rw [ViaRelease, ite_eq_left null]
      exact path.trans direct
    · rw [same]
      exact ready
    · rw [same]
      exact fun _ _ _ _ => rfl
    · rw [same]
      exact fun _ _ => rfl
  obtain ⟨pc, r, heap⟩ := s
  obtain ⟨atTest, held, opcode, size, length, data, _⟩ := copy
  dsimp only at atTest held opcode size length data links header ⊢
  subst pc
  have safe : DisjointRead (r 2) 16 base coreRV64GetOp.size :=
    held.1.symm ▸ links.reader.apart
  have ptr : readLE heap (r 13) 8 = old := by rw [held.2.2.2.1]; exact header.1
  have limit : readLE heap (r 13 + 16) 8 = old + word cap := by
    rw [held.2.2.2.1]
    exact header.2.2
  obtain ⟨q, run, target, link, arg, count, writes, saved⟩ :=
    releaseWithAccess (mode := some p) links.reader.mapped (Need.some.mpr access.text)
      (Need.some.mpr (by rw [held.1]; exact access.slots access.stack.2))
      (Need.some.mpr (by rw [held.2.2.2.1]; exact access.limits)) links.aligned safe ptr null limit
  have stack : q.regs 2 = w.sp :=
    (saved 2 (by decide) (by decide) (by decide)).trans held.1
  rw [held.1, held.2.2.1, held.2.2.2.1] at writes
  have frame : Framed heap q.mem w.sp 16 := by rw [writes]; exact Heap.save_frame _ _ _ _
  have slots := Heap.save_words heap w.sp vec w.dst
  rw [show Heap.save heap w.sp vec w.dst = q.mem from writes.symm] at slots
  have writesLive := Heap.of_framed (live := live) frame
  have image := (links.after writesLive).release.mapped
  obtain ⟨⟨pc, a, out⟩, reply, resumed, intact⟩ :=
    runtime q (CheckedTrace.reaches (path.trans run)) null target image stack link arg count
  have pcEq := resumed.1.trans link
  have regs := resumed.2.1
  have keep := resumed.2.2
  dsimp only at pcEq regs keep intact
  subst pc
  have restore : HeldAt vec w initial (put (put a 12 w.dst) 13 vec) := by
    simp (config := { decide := true }) (disch := decide) only [HeldAt, put_apply, regs,
      saved, ↓reduceIte, true_and]
    exact ⟨held.1, held.2.1, held.2.2.2.2⟩
  have kept := writesLive.respond keep
  have text := (links.after kept).reader
  have recover := Heap.reload links.stack keep slots
  obtain ⟨u, resume, ready⟩ :=
    afterReleaseWithAccess (mode := some p) text.mapped (Need.some.mpr access.text)
      (Need.some.mpr (access.slots access.stack.1)) restore recover.2 recover.1
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using size)
      (by simpa (disch := decide) only [regs, saved] using length)
      (by simpa (disch := decide) only [regs, saved] using data)
  have same := ready.2.1
  refine ⟨u, ?_, ?_⟩
  · rw [ViaRelease, ite_eq_right null]
    exact ⟨q, _, path.trans run, target, by rw [target]; exact image,
      by rw [target]; exact access.delete, stack, link, arg, count, reply, resumed, intact, resume⟩
  rw [same]
  refine ⟨ready, kept, fun i hi => (intact i hi).trans ?_⟩
  exact frame.byte (buffer.apart links.stack).flip hi

end BtcLean.Impl.ISA.RV64.GetOp
