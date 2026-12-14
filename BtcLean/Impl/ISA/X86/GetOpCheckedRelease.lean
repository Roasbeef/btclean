import BtcLean.Impl.ISA.X86.GetOpAlloc
import BtcLean.Impl.ISA.X86.GetOpInstall
import BtcLean.Impl.ISA.X86.GetOpBufferAccess

/-!
  # Checked release of the old x86-64 buffer

  The old pointer test follows the byte copy. A non-null pointer
  requires the mapped sized delete and the caller's release contract.
  That contract concerns the bytes at the new pointer, independently
  of which bytes the reader copied there.

  Checked claims:
  * The null path skips the helper. The non-null path reaches it with
    the old pointer and capacity and resumes at its return offset.
  * Both paths reach the header update and preserve every copied byte
    and each live read outside the call slots.
  * The checked trace records the two arguments and the saved return PC.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {live : Word → Prop} {p : Permissions} {respond : State → Option State}
  {start s : State} {w : Area} {base vec src old fresh fs : Word} {cap n : Nat}
  {op : UInt8}

/-- The null path takes only checked steps. A non-null pointer reaches
the linked sized delete and resumes with the copied bytes intact. -/
def ViaRelease (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (base sp old : Word) (cap : Nat) (fresh : Word) (n : Nat) (s t : State) : Prop :=
  if old = 0 then CheckedTrace p s t else
    ∃ call back, CheckedTrace p s call ∧ call.pc = deletePC base ∧
      Mapped call.pc coreAMD64SizedDelete call.mem ∧
      UserSpan p.executable call.pc coreAMD64SizedDelete.size ∧ call.regs 4 = sp - 8 ∧
      readLE call.mem (sp - 8) 8 = base + 479 ∧ call.regs 7 = old ∧ call.regs 6 = word cap ∧
      respond call = some back ∧ Resumes live call back ∧
      (∀ i, i < n → back.mem (fresh + word i) = call.mem (fresh + word i)) ∧
      CheckedTrace p back t

/-- Continuing with checked steps preserves the exact release path. -/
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
    (copy : Copied base vec src fresh fs w start.mem op n s)
    (buffer : Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) old cap fresh n)
    (header : Output.Header s.mem vec old old (old + word cap)) :
    ∃ u, ViaRelease p live respond base w.sp old cap fresh n start u ∧
      Prepared base vec fresh fs w u.mem op n u ∧
      Heap.Preserved live (w.sp - 8) 24 s.mem u.mem ∧
      ∀ i, i < n → u.mem (fresh + word i) = s.mem (fresh + word i) := by
  by_cases null : old = 0
  · obtain ⟨_, u, direct, ready⟩ :=
      skipReleaseWithAccess (mode := some p) (Need.some.mpr access.text)
        (Need.some.mpr (by simpa using access.header.1.field 0 8 (by decide)))
        s copy links.reader.mapped (header.1.trans null)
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
  have entry : (deletePC base).toNat < 2 ^ 47 := by
    simpa only [BitVec.add_zero] using (access.delete.2 0 (by decide +kernel)).1
  obtain ⟨_, q, run, target, stack, arg, count, segment, writes, saved⟩ :=
    releaseWithAccess (mode := some p) (fs := fs) (Need.some.mpr access.text)
      (Need.some.mpr entry) (Need.some.mpr (by rw [held.1]; exact callSlots access.stack.2))
      (Need.some.mpr (by rw [held.2.2.2]; exact access.header.1))
      f links.reader.mapped safe ptr null limit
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
  obtain ⟨⟨pc, a, fl, out, seg⟩, reply, resumed, intact⟩ :=
    runtime q (CheckedTrace.reaches (path.trans run)) null target image stack link arg count
  have pcEq := resumed.1.trans link
  obtain ⟨_, top, fsEq, regs, keep⟩ := id resumed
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
  obtain ⟨_, u, resume, ready⟩ :=
    afterReleaseWithAccess (mode := some p) (fs := fs) (Need.some.mpr access.text)
      (Need.some.mpr (callSlots access.stack.1).1) fl text.mapped restore
      (by simpa (disch := decide) only [regs, saved] using opcode)
      (by simpa (disch := decide) only [regs, saved] using size)
      recover.1 recover.2
  have same := ready.2.1
  refine ⟨u, ?_, ?_⟩
  · rw [ViaRelease, ite_eq_right null]
    rw [stack] at link
    exact ⟨q, _, path.trans run, target, by rw [target]; exact image,
      by rw [target]; exact access.delete, stack, link, arg, count, reply, resumed, intact, resume⟩
  rw [same]
  refine ⟨ready, kept, fun i hi => (intact i hi).trans ?_⟩
  exact frame.byte (buffer.apart links.slots).flip hi

end BtcLean.Impl.ISA.X86.GetOp
