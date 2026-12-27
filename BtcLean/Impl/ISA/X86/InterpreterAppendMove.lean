import BtcLean.Impl.ISA.X86.InterpreterAppendEnter
import BtcLean.Impl.ISA.X86.InterpreterInsertCode
import BtcLean.Impl.ISA.X86.InterpreterMoveLoop

/-!
  # Moving the old headers in the push function on x86-64

  All old headers move to the start of the new block, in front of the new
  header. The old block then goes back to the allocator.

  Checked claims:
  * Every old header is in the new block before the release.
  * The release names the old block and its exact size.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core (Relocated)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out array place a : Word} {n len : Nat} {g : Nat → Word}

/-- One round of the loop. -/
private theorem appendRound
    (ex : UserSpan p.executable coreAMD64StackPushBase coreAMD64StackPush.size) :
    MoveRound p coreAMD64StackPushBase coreAMD64StackPush fs 440 469 (g 3) g := by
  intro m r f src dest linked held read write
  obtain ⟨kept, r0, r2⟩ := held
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kept
  obtain ⟨r3, r4, r5, r12, r13, r14, r15⟩ := kept
  have s0 : UserSpan p.readable src 16 := by simpa using read.field 0 16 (by decide)
  have s16 : UserSpan p.readable (src + 16#64) 8 := read.field 16 8 (by decide)
  have w0 : UserSpan p.writable dest 16 := by simpa using write.field 0 16 (by decide)
  have w16 : UserSpan p.writable (dest + 16#64) 8 := write.field 16 8 (by decide)
  x86_steps 3 linked ex write [r0, r2, r3]
  round_done src (g 3) [r3, r4, r5, r12, r13, r14, r15]

/-- The registers after the loop. -/
def appendFreed (out vec array : Word) (n len : Nat) : Nat → Word :=
  put (append out vec (word len) (array + word (24 * n)) array n) 3 (array + word (24 * (n + 1)))

/-- The loop, if there are old headers. -/
private theorem appendLoop (helpers : StackHelpers p m) (top : r 4 = sp)
    (at_ : place = array + word (24 * n))
    (kept : ∀ j ∈ calleeSaved, r j = append out vec (word len) place array n j)
    (block : r 1 = a) (write : UserSpan p.writable (place + 8#64) 8)
    (fill : UserSpan p.writable array (24 * n)) (read : UserSpan p.readable out (24 * n))
    (apart : DisjointRead array (24 * n) out (24 * n)) (small : n ≤ 4000256) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 415, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 485 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
      (∀ j ∈ calleeSaved, t.regs j =
        put (append out vec (word len) place array n) 3 place j) ∧
      Relocated (storeLE 8 m (place + 8#64) (a + word len)) t.mem out array n) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [append] at r3 r5 r12 r13 r14 r15
  by_cases none : n = 0
  · subst none
    have here : array = place := by rw [at_]; exact (BitVec.add_zero _).symm
    x86_steps 3 linked ex write [top, block, r3, r5, r12, r13, r14, r15,
      show word (24 * 0) = 0#64 from rfl, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 485
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
      by simp [calleeSaved, put_apply, append, r5, r12, r13, r14, r15, here],
      fun _ _ _ => rfl, by simp⟩
  · refine CheckedArrives.andThen (mid := fun t => t.pc = coreAMD64StackPushBase + 440 ∧
      t.fsBase = fs ∧ Cursors (put (append out vec (word len) place array n) 4 sp)
        out array t.regs ∧
      t.mem = storeLE 8 m (place + 8#64) (a + word len)) ?_ ?_
    · x86_steps 3 linked ex write [top, block, r3, r5, r12, r13, r14, r15,
        Counts.differ out (n := 24 * n) (by omega) (by omega),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] 440
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨by
        simp [put_apply, append, top, r3, r5, r12, r13, r14, r15], by simp [put_apply],
        by simp [put_apply]⟩, rfl⟩
    rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, tlsE, held, mem1⟩
    dsimp only at pcE tlsE held mem1
    subst pcE tlsE
    have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
    refine CheckedArrives.andThen (moveAll (m := m1) (i := 0) (appendRound (fs := fs1)
      (g := put (append out vec (word len) place array n) 4 sp) ex)
      (helpers.trace path1 .push).1 ex read fill
      apart small (by omega) (by simp [put_apply, append]) ⟨fun _ _ _ => rfl, by simp⟩
      (by rw [zero, zero]; exact held)) ?_
    rintro ⟨pc2, r2, f2, m2, fs2⟩ path2 ⟨pcE, tlsE, held2, moved⟩
    dsimp only at pcE tlsE held2 moved
    subst pcE tlsE
    obtain ⟨kept2, r0, -⟩ := held2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      put_apply, append, Nat.reduceEqDiff, ↓reduceIte] at kept2
    obtain ⟨s3, s4, s5, s12, s13, s14, s15⟩ := kept2
    have code2 := ((helpers.trace path1).trace path2 .push).1
    simp only [Helper.base, Helper.image] at code2
    x86_steps 1 code2 ex write [s3, s4, s5, s12, s13, s14, s15] 485
    refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, s4], rfl, ?_, ?_⟩
    · rw [lastPlace (by omega) small]
      simp [calleeSaved, put_apply, append, at_, s5, s12, s13, s14, s15]
    · exact mem1 ▸ moved

/-- After the loop the old block is released. -/
private theorem appendRelease (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j =
      put (append out vec (word len) (array + word (24 * n)) array n) 3 (array + word (24 * n)) j)
    (null : n = 0 ↔ out = 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 485, r, f, m, fs⟩ (fun t =>
      if n = 0 then t.pc = coreAMD64StackPushBase + 509 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = appendFreed out vec array n len j) ∧ t.mem = m
      else Calling sp fs (appendFreed out vec array n len) m
        (HeapService.delete).base (coreAMD64StackPushBase + 509) t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [append, put_apply, Nat.reduceEqDiff, ↓reduceIte] at r3 r5 r12 r13 r14 r15
  have next : array + word (24 * n) + 24#64 = array + word (24 * (n + 1)) :=
    Relocated.advanceSlot array n
  have next' : array + (word (24 * n) + 24#64) = array + word (24 * (n + 1)) := by
    rw [← BitVec.add_assoc, next]
  by_cases none : n = 0
  · have zero : (out == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [top, r3, r14, next', zero, ↓reduceIte] 509
    refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl, ?_, rfl⟩
    subst none
    simp [calleeSaved, put_apply, append, appendFreed, r5, r12, r13, r14, r15]
  · have some : (out == 0#64) = false := by simpa using mt null.mpr none
    simp only [none, ↓reduceIte]
    x86_walk linked ex room [top, r3, r5, r14, next', some, stop, Counts.span, Counts.distance,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, append, appendFreed, r5, r12, r13, r14, r15]

/-- From the new element to the state without the old block. -/
theorem appendMove (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = append out vec (word len) (array + word (24 * n)) array n j)
    (block : r 1 = a) (write : UserSpan p.writable (array + word (24 * n) + 8#64) 8)
    (fill : UserSpan p.writable array (24 * (n + 1))) (read : UserSpan p.readable out (24 * n))
    (apart : DisjointRead array (24 * (n + 1)) out (24 * n)) (small : n ≤ 4000256)
    (null : n = 0 ↔ out = 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (gap : DisjointRead array (24 * (n + 1)) (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 415, r, f, m, fs⟩ (fun t => ∃ heap,
      Parted (storeLE 8 m (array + word (24 * n) + 8#64) (a + word len)) heap out array n n ∧
      if n = 0 then t.pc = coreAMD64StackPushBase + 509 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = appendFreed out vec array n len j) ∧ t.mem = heap
      else Calling sp fs (appendFreed out vec array n len) heap
        (HeapService.delete).base (coreAMD64StackPushBase + 509) t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  have field : array + word (24 * n) + 8#64 = array + BitVec.ofNat 64 (24 * n + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine CheckedArrives.andThen (appendLoop (fs := fs) (f := f) helpers top rfl kept block write
    (by simpa using fill.field 0 (24 * n) (by omega)) read
    (by simpa using apart.storeField 0 (24 * n) (by omega)) small) ?_
  rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, top1, tlsE, kept1, first⟩
  dsimp only at pcE top1 tlsE kept1 first
  subst pcE tlsE
  have stop1 : readLE m1 (vec + 16#64) 8 = out + word (24 * n) := by
    rw [first.1 _ _ (by simpa using gap.storeField 0 (24 * n) (by omega)),
      field, (gap.storeField (24 * n + 8) 8 (by omega)).read_store, stop]
  obtain ⟨valid, t, path2, done⟩ := appendRelease (f := f1) (fs := fs1) (helpers.trace path1) room
    top1 kept1 null access stop1
  exact ⟨valid, t, path2, m1, ⟨m1, first, fun _ _ _ => rfl, by simp⟩, done⟩

end BtcLean.Impl.ISA.X86.Interpreter
