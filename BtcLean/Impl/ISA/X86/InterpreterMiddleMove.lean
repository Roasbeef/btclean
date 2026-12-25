import BtcLean.Impl.ISA.X86.InterpreterMiddleEnter
import BtcLean.Impl.ISA.X86.InterpreterMoveLoop

/-!
  # Moving the old headers around a new one on x86-64

  The headers below the place move to the start of the new block, and the
  headers above it move behind the new header. The old block then goes back
  to the allocator.

  Checked claims:
  * Every old header is in the new block before the release.
  * The release names the old block and its exact size.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core (Relocated)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out array place a : Word} {i n len : Nat} {g : Nat → Word}

/-- One round of the first loop. -/
private theorem firstRound (ex : UserSpan p.executable growEntry coreAMD64StackCopy.size) :
    MoveRound p growEntry coreAMD64StackCopy fs 304 333 (g 3) g := by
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

/-- One round of the second loop. -/
private theorem secondRound (ex : UserSpan p.executable growEntry coreAMD64StackCopy.size) :
    MoveRound p growEntry coreAMD64StackCopy fs 368 397 (g 5) g := by
  intro m r f src dest linked held read write
  obtain ⟨kept, r0, r2⟩ := held
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kept
  obtain ⟨r3, r4, r5, r12, r13, r14, r15⟩ := kept
  have s0 : UserSpan p.readable src 16 := by simpa using read.field 0 16 (by decide)
  have s16 : UserSpan p.readable (src + 16#64) 8 := read.field 16 8 (by decide)
  have w0 : UserSpan p.writable dest 16 := by simpa using write.field 0 16 (by decide)
  have w16 : UserSpan p.writable (dest + 16#64) 8 := write.field 16 8 (by decide)
  x86_steps 3 linked ex write [r0, r2, r5]
  round_done src (g 5) [r3, r4, r5, r12, r13, r14, r15]

/-- The registers after both loops. -/
def middleFreed (out vec array : Word) (i n : Nat) : Nat → Word
  | 3 => out + word (24 * i)
  | 5 => if i < n then word (24 * (n - i)) else out + word (24 * n)
  | 12 => out
  | 13 => vec
  | 14 => array + word (24 * (n + 1))
  | _ => array

/-- The first loop, if there are headers below the place. -/
private theorem middleBelow (linked : Linked p m) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = middle out vec place array i n j) (block : r 1 = a)
    (size : r 2 = word len) (write : UserSpan p.writable (place + 8#64) 8)
    (fill : UserSpan p.writable array (24 * i)) (read : UserSpan p.readable out (24 * i))
    (apart : DisjointRead array (24 * i) out (24 * i)) (small : i ≤ 1024) :
    CheckedArrives p ⟨growEntry + 280, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 349 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
      (∀ j ∈ calleeSaved, t.regs j = middle out vec (array + word (24 * i)) array i n j) ∧
      Relocated (storeLE 8 m (place + 8#64) (a + word len)) t.mem out array i) := by
  have code := linked
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [middle] at r3 r5 r12 r13 r14 r15
  by_cases none : i = 0
  · subst none
    x86_steps 3 linked ex write [top, block, size, r3, r5, r12, r13, r14, r15,
      show word (24 * 0) = 0#64 from rfl, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 349
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
      by simp [calleeSaved, put_apply, middle, r3, r5, r12, r13, r15, word],
      fun _ _ _ => rfl, by simp⟩
  · refine CheckedArrives.andThen (mid := fun t => t.pc = growEntry + 304 ∧ t.fsBase = fs ∧
      Cursors (put (middle out vec place array i n) 4 sp) out array t.regs ∧
      t.mem = storeLE 8 m (place + 8#64) (a + word len)) ?_ ?_
    · x86_steps 3 linked ex write [top, block, size, r3, r5, r12, r13, r14, r15,
        Counts.differ out (n := 24 * i) (by omega) (by omega),
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] 304
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨by
        simp [put_apply, middle, top, r3, r5, r12, r13, r14, r15], by simp [put_apply],
        by simp [put_apply]⟩, rfl⟩
    rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, tlsE, held, mem1⟩
    dsimp only at pcE tlsE held mem1
    subst pcE tlsE
    have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
    refine CheckedArrives.andThen (moveAll (m := m1) (i := 0) (firstRound (fs := fs1)
      (g := put (middle out vec place array i n) 4 sp) ex) (code.trace path1 .copy).1 ex read fill
      apart small (by omega) (by simp [put_apply, middle]) ⟨fun _ _ _ => rfl, by simp⟩
      (by rw [zero, zero]; exact held)) ?_
    rintro ⟨pc2, r2, f2, m2, fs2⟩ path2 ⟨pcE, tlsE, held2, moved⟩
    dsimp only at pcE tlsE held2 moved
    subst pcE tlsE
    obtain ⟨kept2, r0, -⟩ := held2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      put_apply, middle, Nat.reduceEqDiff, ↓reduceIte] at kept2
    obtain ⟨s3, s4, s5, s12, s13, s14, s15⟩ := kept2
    have code2 := ((code.trace path1).trace path2 .copy).1
    simp only [Code.base, Code.image] at code2
    x86_steps 1 code2 ex write [s3, s4, s5, s12, s13, s15] 349
    refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, s4], rfl, ?_, ?_⟩
    · rw [lastPlace (by omega) small]
      simp [calleeSaved, put_apply, middle, s3, s5, s12, s13, s15]
    · exact mem1 ▸ moved

/-- The second loop, if there are headers above the place. -/
private theorem middleAbove (linked : Linked p m) (top : r 4 = sp) (le : i ≤ n)
    (kept : ∀ j ∈ calleeSaved, r j = middle out vec (array + word (24 * i)) array i n j)
    (fill : UserSpan p.writable (array + word (24 * (i + 1))) (24 * (n - i)))
    (read : UserSpan p.readable (out + word (24 * i)) (24 * (n - i)))
    (apart : DisjointRead (array + word (24 * (i + 1))) (24 * (n - i)) (out + word (24 * i))
      (24 * (n - i))) (small : n ≤ 1024) :
    CheckedArrives p ⟨growEntry + 349, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 413 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
      (∀ j ∈ calleeSaved, t.regs j = middleFreed out vec array i n j) ∧
      Relocated m t.mem (out + word (24 * i)) (array + word (24 * (i + 1))) (n - i)) := by
  have code := linked
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [middle] at r3 r5 r12 r13 r14 r15
  have next : array + word (24 * i) + 24#64 = array + word (24 * (i + 1)) :=
    Relocated.advanceSlot array i
  have next' : array + (word (24 * i) + 24#64) = array + word (24 * (i + 1)) := by
    rw [← BitVec.add_assoc, next]
  by_cases last : i = n
  · subst last
    x86_steps 1 linked ex fill [top, r3, r5, r12, r13, r14, r15, next', beq_self_eq_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 413
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
      by simp [calleeSaved, put_apply, middleFreed, r3, r5, r12, r13, r15],
      fun _ _ _ => rfl, by simp⟩
  · have differ : (out + word (24 * i) == out + word (24 * n)) = false := by
      simpa using mt (Relocated.sameSlot out le small).mp last
    refine CheckedArrives.andThen (mid := fun t => t.pc = growEntry + 368 ∧ t.fsBase = fs ∧
      Cursors (put (middle out vec (array + word (24 * (i + 1))) array i n) 4 sp)
        (out + word (24 * i)) (array + word (24 * (i + 1))) t.regs ∧ t.mem = m) ?_ ?_
    · x86_steps 2 linked ex fill [top, r3, r5, r12, r13, r14, r15, next', differ,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 368
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, ⟨by
        simp [put_apply, middle, top, r3, r5, r12, r13, r15], by simp [put_apply],
        by simp [put_apply]⟩, rfl⟩
    rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, tlsE, held, mem1⟩
    dsimp only at pcE tlsE held mem1
    subst pcE tlsE
    have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
    have stop : out + word (24 * n) = out + word (24 * i) + word (24 * (n - i)) := by
      rw [BitVec.add_assoc, Counts.add]
      congr 2
      omega
    refine CheckedArrives.andThen (moveAll (m := m1) (i := 0) (secondRound (fs := fs1)
      (g := put (middle out vec (array + word (24 * (i + 1))) array i n) 4 sp) ex)
      (code.trace path1 .copy).1 ex read fill
      apart (by omega) (by omega) (by simp [put_apply, middle, stop])
      ⟨fun _ _ _ => rfl, by simp⟩ (by rw [zero, zero]; exact held)) ?_
    rintro ⟨pc2, r2, f2, m2, fs2⟩ path2 ⟨pcE, tlsE, held2, moved⟩
    dsimp only at pcE tlsE held2 moved
    subst pcE tlsE
    obtain ⟨kept2, r0, -⟩ := held2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      put_apply, middle, Nat.reduceEqDiff, ↓reduceIte] at kept2
    obtain ⟨s3, s4, s5, s12, s13, s14, s15⟩ := kept2
    have code2 := ((code.trace path1).trace path2 .copy).1
    simp only [Code.base, Code.image] at code2
    have span : out + (word (24 * n) + (-(out + word (24 * i)) + 18446744073709551592#64)) =
        out + word (24 * i) + (word (24 * (n - i)) +
          (18446744073709551592#64 + -(out + word (24 * i)))) := by
      rw [← BitVec.add_assoc, stop, BitVec.add_assoc, BitVec.add_comm (-_)]
    have rest : out + (word (24 * n) + -(out + word (24 * i))) = word (24 * (n - i)) := by
      rw [← BitVec.add_assoc, stop, BitVec.add_comm (out + _), BitVec.add_assoc,
        BitVec.add_right_neg, BitVec.add_zero]
    have ends : array + (word (24 * (i + 1)) + word (24 * (n - i))) =
        array + word (24 * (n + 1)) := by
      rw [Counts.add]
      congr 2
      omega
    x86_steps 1 code2 ex fill [s3, s4, s5, s12, s13, s14, s15] 413
    refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, s4], rfl, ?_, mem1 ▸ moved⟩
    rw [span, lastPlace (by omega) (by omega), ends, rest]
    simp [calleeSaved, put_apply, middleFreed, s3, s12, s13, s15, show i < n by omega]

/-- After the loops the old block is released. -/
private theorem middleRelease (linked : Linked p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j = middleFreed out vec array i n j)
    (null : n = 0 ↔ out = 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 413, r, f, m, fs⟩ (fun t =>
      if n = 0 then t.pc = growEntry + 433 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = middleFreed out vec array i n j) ∧ t.mem = m
      else Calling sp fs (middleFreed out vec array i n) m
        (HeapService.delete).base (growEntry + 433) t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have all := kept
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [middleFreed] at r3 r5 r12 r13 r14 r15
  by_cases none : n = 0
  · have zero : (out == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [top, r12, zero, ↓reduceIte] 433
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, none ▸ all, rfl⟩
  · have some : (out == 0#64) = false := by simpa using mt null.mpr none
    simp only [none, ↓reduceIte]
    x86_walk linked ex room [top, r12, r13, some, stop, Counts.span, Counts.distance,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · intro j mem
      rw [← all j mem]
      revert j
      simp [calleeSaved, put_apply]

/-- From the new element to the state without the old block. -/
theorem middleMove (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = middle out vec (array + word (24 * i)) array i n j)
    (block : r 1 = a) (size : r 2 = word len) (le : i ≤ n)
    (write : UserSpan p.writable (array + word (24 * i) + 8#64) 8)
    (fill : UserSpan p.writable array (24 * (n + 1))) (read : UserSpan p.readable out (24 * n))
    (apart : DisjointRead array (24 * (n + 1)) out (24 * n)) (small : n ≤ 1024)
    (null : n = 0 ↔ out = 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (gap : DisjointRead array (24 * (n + 1)) (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 280, r, f, m, fs⟩ (fun t => ∃ heap,
      Parted (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) heap out array i n ∧
      if n = 0 then t.pc = growEntry + 433 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = middleFreed out vec array i n j) ∧ t.mem = heap
      else Calling sp fs (middleFreed out vec array i n) heap
        (HeapService.delete).base (growEntry + 433) t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  have field : array + word (24 * i) + 8#64 = array + BitVec.ofNat 64 (24 * i + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine CheckedArrives.andThen (middleBelow (fs := fs) (f := f) linked top kept block size write
    (by simpa using fill.field 0 (24 * i) (by omega))
    (by simpa using read.field 0 (24 * i) (by omega))
    (by simpa using (apart.storeField 0 (24 * i) (by omega)).field 0 (24 * i) (by omega))
    (by omega)) ?_
  rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨pcE, top1, tlsE, kept1, first⟩
  dsimp only at pcE top1 tlsE kept1 first
  subst pcE tlsE
  refine CheckedArrives.andThen (middleAbove (fs := fs1) (f := f1) (linked.trace path1) top1 le
    kept1 (fill.field (24 * (i + 1)) (24 * (n - i)) (by omega))
    (read.field (24 * i) (24 * (n - i)) (by omega))
    ((apart.storeField (24 * (i + 1)) (24 * (n - i)) (by omega)).field (24 * i) (24 * (n - i))
      (by omega)) small) ?_
  rintro ⟨pc2, r2, f2, m2, fs2⟩ path2 ⟨pcE, top2, tlsE, kept2, second⟩
  dsimp only at pcE top2 tlsE kept2 second
  subst pcE tlsE
  have stop2 : readLE m2 (vec + 16#64) 8 = out + word (24 * n) := by
    rw [second.1 _ _ (gap.storeField (24 * (i + 1)) (24 * (n - i)) (by omega)),
      first.1 _ _ (by simpa using gap.storeField 0 (24 * i) (by omega)),
      field, (gap.storeField (24 * i + 8) 8 (by omega)).read_store, stop]
  obtain ⟨valid, t, path3, done⟩ := middleRelease (f := f2) (fs := fs2)
    ((linked.trace path1).trace path2) room top2 kept2 null access stop2
  exact ⟨valid, t, path3, m2, ⟨m1, first, second⟩, done⟩

end BtcLean.Impl.ISA.X86.Interpreter
