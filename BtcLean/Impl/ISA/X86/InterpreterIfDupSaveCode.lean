import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The copy of OP_IFDUP on x86-64

  The code first copies the top element to a vector in the frame. RDI has the
  address of the new block here, and the code tests the copy afterwards.

  Checked claims:
  * The machine steps of each part of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def saveRaw := isa_region coreAMD64EvalScript 4755 168
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨4755, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 8157 7
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨8157, nullCode, _, by decide +kernel, nullRaw.property⟩

private def fewRaw := isa_region coreAMD64EvalScript 9426 31
private def fewCode := fewRaw.val
private def fewPart : Slice := ⟨9426, fewCode, _, by decide +kernel, fewRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 10155 26
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨10155, byteCode, _, by decide +kernel, byteRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out head a b : Word} {r g : Nat → Word}
  {f : Flags} {count cap n : Nat}

/-- An empty stack. -/
theorem ifDupFew : FewCode 4755 10242 0 := by
  intro p m fs sp vec out r f count cap b frame few
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain rfl : count = 0 := by omega
  have start : out + word (24 * 0) = out := BitVec.add_zero out
  rw [start] at last
  refine enterSlice savePart saveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, by simp [put_apply],
    by simp [put_apply, frame], by simp [put_apply], rfl, .refl⟩

/-- The code finds the top element and asks for a block. -/
theorem ifDupFirst (body : Body p m sp vec out (count + 1) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (place : head = out + word (24 * count)) (h0 : readLE m head 8 = a)
    (h1 : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 4755, r, f, m, fs⟩ (fun u => ∃ g heap,
      g 5 = r 5 ∧ g 12 = r 12 ∧ Changes (spots sp [(672#64, 24)]) m heap ∧
      (g 13 = head ∧ g 3 = word n ∧ g 14 = word n) ∧
      Requested fs sp g 4854 4851 n heap u 7) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have start := back_from (k := 1) place
  have some' := Counts.differ out (n := 24 * (count + 1)) (by omega) (by omega)
  have long : (word (24 * (count + 1)) == 0#64) = false := by
    rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    simp
  simp only [word, Nat.reduceMul] at start
  have R := rd count 1 (by decide) fits
  have D := far count 1 (by decide) fits
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice savePart saveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, some', long, Counts.span, Counts.distance,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 code ex room [frame, vecAt, first, last, start, h0, h1, foreignField D,
    foreignFirst D, Counts.span, Counts.distance]
  request_code code ex room linked top frame short
    (put (put (put r 13 head) 3 (word n)) 14 (word n))
    (put (put (put r 13 head) 3 (word n)) 14 (word n)) nullPart nullCode 0
    (List.forall_mem_singleton.mpr (room.store 672#64 24 (by decide))) [frame]

/-- The registers of the copy. -/
def ifDupRegs (g : Nat → Word) (n : Nat) (_ : Word) : Nat → Word :=
  put (put g 3 (word n)) 14 (word n)

/-- What the code has in other registers after the copy: the start and the end
of the contents. -/
def ifDupHeld (n : Nat) (b : Word) (t : State) : Prop := t.regs 7 = b ∧ t.regs 0 = b + word n

/-- The new block for the copy. -/
theorem ifDupGot (p : Permissions) : GotCode p 4851 4854 7 := by
  got_code savePart saveCode 96 99

/-- The copy starts. -/
theorem ifDupHold (at_ : head = out + word (24 * count)) (short : n ≤ 520)
    (frame : g 5 = sp + 1840#64) (ok : g 13 = head ∧ g 3 = word n ∧ g 14 = word n) (w : Word) :
    HoldCode p fs sp vec out (count + 1) cap head a (sp + 672#64) w n g 4854 4909
      (if n = 0 then 9436 else if n = 1 then 10169 else 4916) (ifDupRegs g n) (ifDupHeld n) 7 := by
  intro m b r f body top kept block spill h0 h1 from_ into
  obtain ⟨linked, room, -, -, -, -, -, -, -, fits, small, rd, -, far, -⟩ := body
  have R := rd count 1 (by decide) fits
  have D := far count 1 (by decide) fits
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  obtain ⟨g1, g2, g3⟩ := ok
  rw [calleeSaved_all] at kept
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 99 linked rfl (by decide) fun here ex => ?_
  x86_steps 3 here ex room [q3, q5, q12, q13, q14, q15, g1, g2, frame, block, h0, h1,
    foreignField D, foreignFirst D, Counts.distance, sizeFew short]
  refine holdSplit (by
      dsimp only
      change Changes (spots _ [(_, 24)]) _ _
      spot_changes) (by dsimp only; x86_norm [BitVec.add_zero])
    (by dsimp only; x86_norm [BitVec.add_comm]) (fun few keep => ?_) fun many => ?_
  · simp only [few, decide_true, ↓reduceIte] at keep ⊢
    generalize storeLE 8 (storeLE 8 (storeLE 8 m (sp + 688#64) (word n + b)) (sp + 672#64) b)
      (sp + 680#64) b = heap at keep ⊢
    have linked' := linked.changes keep (List.forall_mem_singleton.mpr
      (room.store 672#64 24 (by decide)))
    refine enterSlice fewPart fewCode 0 linked' rfl (by decide) fun code ex => ?_
    refine (Nat.le_one_iff_eq_zero_or_eq_one.mp few).elim (fun zero => ?_) fun one => ?_
    · subst zero
      x86_steps 2 code ex room [block, show ((word 0 == 1#64) = false) by decide,
        Bool.false_eq_true, ↓reduceIte] 10
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by same_regs [ifDupRegs, q3, q5, q12, q13, q14, q15, g1, g2, g3], rfl⟩,
        by simp [ifDupHeld, put_apply, block]⟩
    · subst one
      have fromA := from_ (by decide)
      have intoB := into (by decide)
      x86_steps 1 code ex room [block, show ((word 1 == 1#64) = true) by decide, ↓reduceIte]
      refine enterSlice bytePart byteCode 0 linked' rfl (by decide) fun code ex => ?_
      x86_steps 2 code ex room [block] 14
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by same_regs [ifDupRegs, q3, q5, q12, q13, q14, q15, g1, g2, g3, word], rfl⟩,
        by simp [ifDupHeld, put_apply, block, word]⟩
  · simp only [many, decide_false, ↓reduceIte, Bool.false_eq_true]
    x86_steps 1 here ex room [top, block, g1, g2]
    arrive_call [ifDupRegs, q3, q5, q12, q13, q14, q15, g1, g2, g3, block, BitVec.add_comm b]

/-- The copy returns. -/
theorem ifDupBack (many : 1 < n) : BackCode p fs sp vec out count cap (ifDupRegs g n) 4909
    (if n = 0 then 9436 else if n = 1 then 10169 else 4916) (ifDupHeld n) := by
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
  intro m b r f body top kept block
  have same := kept
  split_regs same ifDupRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := same
  refine enterSlice savePart saveCode 154 body.linked rfl (by decide) fun code ex => ?_
  x86_block code 161
  x86_norm [block, q3]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by simp [ifDupHeld, put_apply]⟩

/-- The copy is complete. An empty element is false, so the code goes to the
release. Otherwise it tests the bytes of the copy. -/
theorem ifDupFinish (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (size : r 3 = word n) (short : n ≤ 520)
    (held : r 7 = b ∧ r 0 = b + word n) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64
        (if n = 0 then 9436 else if n = 1 then 10169 else 4916), r, f, m, fs⟩
      (fun t => Reached fs sp r (if n = 0 then 5027 else 4923)
        (storeLE 8 m (sp + 680#64) (b + word n)) t ∧ t.regs 7 = b) := by
  obtain ⟨start, ends⟩ := held
  by_cases none : n = 0
  · subst none
    simp only [↓reduceIte]
    refine enterSlice fewPart fewCode 10 linked rfl (by decide) fun code ex => ?_
    x86_steps 3 code ex room [frame, ends, size, show ((word 0 == 0#64) = true) by decide,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩,
      start⟩
  · simp only [none, ↓reduceIte]
    by_cases one : n = 1
    · simp only [one, ↓reduceIte] at ends ⊢
      refine enterSlice bytePart byteCode 14 linked rfl (by decide) fun code ex => ?_
      x86_steps 2 code ex room [frame, ends]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl,
        rfl⟩, start⟩
    · simp only [one, ↓reduceIte]
      refine enterSlice savePart saveCode 161 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [frame, ends]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl,
        rfl⟩, start⟩

end BtcLean.Impl.ISA.X86.Interpreter
