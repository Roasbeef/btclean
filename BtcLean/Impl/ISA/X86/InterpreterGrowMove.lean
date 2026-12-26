import BtcLean.Impl.ISA.X86.InterpreterMoveLoop

/-!
  # Moving the old headers of a growing stack on x86-64

  The headers move to the new block one by one. The old block then goes
  back to the allocator, if there was one.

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
  {sp fs vec out array place a : Word} {n len : Nat}

/-- The end behind the new element, computed from the last old header. -/
private theorem lastHeader (some : 0 < n) (small : n ≤ 4000256) :
    ((out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3) <<< 3 + 48#64 =
      word (24 * (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Counts.value (by omega),
    Counts.value (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Without old headers the loop and the release are skipped. -/
private theorem moveNone (linked : Linked p m) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing 0 vec place array 0 j) (block : r 1 = a)
    (size : r 2 = word len) (write : UserSpan p.writable (place + 8#64) 8) :
    CheckedArrives p ⟨growEntry + 280, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 433 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
      (∀ j ∈ calleeSaved, t.regs j = growing 0 vec (array + word 24) array 0 j) ∧
      t.mem = storeLE 8 m (place + 8#64) (a + word len)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [growing] at r3 r5 r12 r13 r14 r15
  x86_steps 5 linked ex write [top, block, size, r3, r5, r12, r14, r15, word, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] 433
  exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
    by simp [calleeSaved, put_apply, growing, r3, r5, r12, r13, r15, word], rfl⟩

/-- The loop is entered with both cursors at the first header. -/
private theorem moveSome (linked : Linked p m) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec place array n j) (block : r 1 = a)
    (size : r 2 = word len) (write : UserSpan p.writable (place + 8#64) 8) (some : 0 < n)
    (small : n ≤ 4000256) :
    CheckedArrives p ⟨growEntry + 280, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 304 ∧ t.fsBase = fs ∧
      StackCopy.Moving (sp - 8) out (out + word (24 * n)) array out array (fun _ => vec) t.regs ∧
      t.mem = storeLE 8 m (place + 8#64) (a + word len)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [growing] at r3 r5 r12 r13 r14 r15
  x86_steps 3 linked ex write [top, block, size, r3, r5, r12, r14, r15,
    Counts.differ out (n := 24 * n) (by omega) (by omega),
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] 304
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
    by simp [StackCopy.Moving, put_apply, top, r3, r5, r12, r13, r15, BitVec.add_assoc], rfl⟩

/-- After the loop the old block is released. -/
private theorem moveRelease (linked : Linked p m) (room : StackRoom p 4104 112 0 sp)
    (moving : StackCopy.Moving (sp - 8) out (out + word (24 * n)) array (out + word (24 * n))
      (array + word (24 * n)) (fun _ => vec) r) (some : 0 < n) (small : n ≤ 4000256)
    (nonnull : out ≠ 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 333, r, f, m, fs⟩ (fun t =>
      Calling sp fs (growing out vec (array + word (24 * (n + 1))) array n) m
        (HeapService.delete).base (growEntry + 433) t ∧
      t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r5, r12, r13, r3, r15, r0, r2⟩ := moving
  rw [show sp - 8 + 8 = sp from BitVec.sub_add_cancel _ _] at top
  have null : (out == 0#64) = false := by simpa using nonnull
  x86_walk linked ex room [top, r3, r5, r12, r13, r15, beq_self_eq_true, null, stop,
    Counts.span, Counts.distance, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl⟩
  · dsimp only [HeapService.base]; decide
  · rw [linkSlot_eq]; rfl
  · simp only [calleeSaved_all, growing, put_apply, Nat.reduceEqDiff,
      ↓reduceIte, r3, r5, r12, r13, r15, true_and, and_true]
    rw [lastHeader some small]

/-- From the new element to the state without the old block. -/
theorem growMove (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec place array n j) (block : r 1 = a)
    (size : r 2 = word len) (write : UserSpan p.writable (place + 8#64) 8)
    (fill : UserSpan p.writable array (24 * n)) (read : UserSpan p.readable out (24 * n))
    (apart : DisjointRead array (24 * n) out (24 * n)) (small : n ≤ 4000256)
    (null : n = 0 ↔ out = 0) (access : UserSpan p.readable (vec + 16#64) 8)
    (gap : DisjointRead (place + 8#64) 8 (vec + 16#64) 8)
    (gap2 : DisjointRead array (24 * n) (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 280, r, f, m, fs⟩ (fun t => ∃ heap,
      Relocated (storeLE 8 m (place + 8#64) (a + word len)) heap out array n ∧
      if n = 0 then t.pc = growEntry + 433 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = growing out vec (array + word (24 * (n + 1))) array n j) ∧
        t.mem = heap
      else Calling sp fs (growing out vec (array + word (24 * (n + 1))) array n) heap
        (HeapService.delete).base (growEntry + 433) t ∧
        t.regs 7 = out ∧ t.regs 6 = word (24 * n)) := by
  by_cases none : n = 0
  · subst none
    obtain rfl := null.mp rfl
    obtain ⟨user, t, path, pc, top1, tls, kept1, mem⟩ :=
      moveNone (f := f) (fs := fs) linked top kept block size write
    exact ⟨user, t, path, _, ⟨fun _ _ _ => rfl, by simp⟩, pc, top1, tls, kept1, mem⟩
  obtain ⟨user, ⟨pc1, r1, f1, m1, fs1⟩, path1, pc1E, tls1, moving1, mem1⟩ :=
    moveSome (f := f) (fs := fs) linked top kept block size write (by omega) small
  dsimp only at pc1E tls1 moving1 mem1
  subst pc1E tls1
  have code1 : Linked p m1 := linked.trace path1
  have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  obtain ⟨top1, r5, r12, r13, r3, r15, r0, r2'⟩ := moving1
  obtain ⟨-, ⟨pc2, r2, f2, m2, fs2⟩, path2, pc2E, tls2, ⟨same, from2, to2⟩, moved⟩ :=
    moveAll (m := m1) (f := f1) (i := 0) (growRound (fs := fs1) (g := r1) (code1 .copy).2)
      (code1 .copy).1 (code1 .copy).2 read fill apart small (by omega) r3
      ⟨fun _ _ _ => rfl, by simp⟩ ⟨fun _ _ => rfl, by rw [zero, r0], by rw [zero, r2']⟩
  dsimp only at pc2E tls2 same from2 to2 moved
  subst pc2E tls2
  have moving2 : StackCopy.Moving (sp - 8) out (out + word (24 * n)) array (out + word (24 * n))
      (array + word (24 * n)) (fun _ => vec) r2 :=
    ⟨(same 4 (by simp)).trans top1, (same 5 (by simp)).trans r5, (same 12 (by simp)).trans r12,
      (same 13 (by simp)).trans r13, (same 3 (by simp)).trans r3, (same 15 (by simp)).trans r15,
      from2.trans r3, to2⟩
  have stop2 : readLE m2 (vec + 16#64) 8 = out + word (24 * n) := by
    rw [moved.1 _ _ gap2, mem1, gap.read_store, stop]
  obtain ⟨-, t, path3, call, arg, count⟩ :=
    moveRelease (f := f2) (fs := fs2) (code1.trace path2) room moving2 (by omega) small
      (fun eq => none (null.mpr eq)) access stop2
  refine ⟨user, t, path1.trans (path2.trans path3), m2, mem1 ▸ moved, ?_⟩
  rw [ite_eq_right none]
  exact ⟨call, arg, count⟩

end BtcLean.Impl.ISA.X86.Interpreter
