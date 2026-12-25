import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The copy of OP_TUCK on x86-64

  The code copies the top element to a vector in the frame. RDX is the end
  of the stack then and R14 is the place of the second element. For an empty
  element the code already has the end of the outer block in RDI.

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

private def saveRaw := isa_region coreAMD64EvalScript 5940 179
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨5940, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 8164 7
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨8164, nullCode, _, by decide +kernel, nullRaw.property⟩

private def fewRaw := isa_region coreAMD64EvalScript 9457 39
private def fewCode := fewRaw.val
private def fewPart : Slice := ⟨9457, fewCode, _, by decide +kernel, fewRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 11608 15
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨11608, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- Too few elements. -/
theorem tuckFew : FewCode 5940 11310 1 := by few_code 1 savePart saveCode 0

/-- The code finds the top element and asks for a block. -/
theorem tuckFirst : SaveStart 832#64 1 2 5940 6032 6029 (fun _ _ _ => True)
    (fun head n g => g 13 = head ∧ g 3 = word n) := by
  intro p m fs sp vec out head a r f n count cap b enough top frame _ place h0 h1 short
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 1) (k := 1) (by omega) (by decide)
  have start := back_from (k := 1) place
  simp only [word, Nat.reduceMul] at start
  have R := rd count 1 (by decide) fits
  have D := far count 1 (by decide) fits
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice savePart saveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test,
    show ¬count + 1 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 code ex room [frame, vecAt, first, last, start, h0, h1, foreignField D,
    foreignFirst D, Counts.span, Counts.distance]
  request_code code ex room linked top frame short (put (put r 13 head) 3 (word n))
    (put (put r 13 head) 3 (word n)) nullPart nullCode 0
    (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store 832#64 24 (by decide))⟩) [frame]

/-- The registers of the copy. Before a call of memmove R14 still has its old
value. -/
def tuckFirstRegs (g : Nat → Word) (q : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put (put (put g 3 (word n)) 13 (if n = 0 then 0 else q + 18446744073709551592#64)) 14
    (if n ≤ 1 then q + 18446744073709551568#64 else g 14)

/-- What the code still has in other registers after a copy without a call:
the end of the contents and the end of the stack. For an empty element RDI
has the end of the outer block. -/
def tuckHeld (n : Nat) (b : Word) (t : State) : Prop :=
  t.regs 1 = b ∧ (n ≤ 1 → t.regs 0 = b + word n ∧ t.regs 2 = t.regs 14 + 48#64) ∧
    (n = 0 → t.regs 7 = readLE t.mem (readLE t.mem (t.regs 4 + 160#64) 8 + 16#64) 8)

/-- The new block for the copy. -/
theorem tuckFirstGot (p : Permissions) : GotCode p 6029 6032 := by
  got_code savePart saveCode 89 92

/-- The copy starts. -/
theorem tuckFirstHold : SaveHold 832#64 1 6032 6090
    (fun n => if n = 0 then 9489 else if n = 1 then 6112 else 6093)
    (fun head n g => g 13 = head ∧ g 3 = word n) tuckFirstRegs tuckHeld := by
  intro p fs sp vec out head a w g n count cap at_ short frame ok m b r f body top kept block spill
    h0 h1 from_ into
  have body' := body
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, fits, small, rd, -, far, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have R := rd count 1 (by decide) fits
  have D := far count 1 (by decide) fits
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  have place : out + word (24 * (count + 1)) + 18446744073709551592#64 = head :=
    ((BitVec.add_assoc ..).trans (back_from (k := 1) at_ _)).trans (BitVec.add_zero head)
  obtain ⟨g1, g2⟩ := ok
  rw [calleeSaved_all] at kept
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 92 linked rfl (by decide) fun here ex => ?_
  x86_steps 3 here ex room [q3, q5, q12, q13, q14, q15, g1, g2, frame, block, h0, h1,
    foreignField D, foreignFirst D, Counts.distance, sizeFew short]
  refine holdSplit (by
      dsimp only
      change Changes (spots _ [(_, 24)]) _ _
      spot_changes)
    (by dsimp only; x86_norm [BitVec.add_zero]) (by dsimp only; x86_norm [BitVec.add_comm])
    (fun few keep => ?_) fun many => ?_
  · simp only [few, decide_true, ↓reduceIte] at keep ⊢
    generalize built : storeLE 8 (storeLE 8 (storeLE 8 m (sp + 848#64) (word n + b))
      (sp + 832#64) b) (sp + 840#64) b = heap at keep ⊢
    have facts : readLE heap (sp + 160#64) 8 = vec ∧
        readLE heap (vec + 8#64) 8 = out + word (24 * (count + 1)) ∧
        readLE heap (vec + 16#64) 8 = out + word (24 * cap) := by
      rw [← built]
      refine ⟨?_, ?_, ?_⟩ <;>
        x86_norm [vecAt, last, stop, foreignField away, foreignFirst away]
    obtain ⟨vecH, lastH, stopH⟩ := facts
    refine enterSlice fewPart fewCode 0 (linked.changes keep
      (List.forall_mem_singleton.mpr (room.store 832#64 24 (by decide)))) rfl (by decide)
      fun code ex => ?_
    refine (Nat.le_one_iff_eq_zero_or_eq_one.mp few).elim (fun zero => ?_) fun one => ?_
    · subst zero
      x86_steps 2 code ex room [q5, frame, vecH, lastH, stopH, block,
        show ((word 0 == 1#64) = false) by decide, Bool.false_eq_true, ↓reduceIte] 32
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by same_regs [tuckFirstRegs, q3, q5, q12, q13, q14, q15, g1, g2, BitVec.add_assoc], rfl⟩,
        by simp [tuckHeld, put_apply, top, vecH, stopH, block, BitVec.add_assoc, word]⟩
    · subst one
      have fromA := from_ (by decide)
      have intoB := into (by decide)
      x86_steps 1 code ex room [q5, frame, vecH, lastH, stopH, block,
        show ((word 1 == 1#64) = true) by decide, Bool.false_eq_true, ↓reduceIte]
      refine enterSlice bytePart byteCode 0 (linked.changes keep
        (List.forall_mem_singleton.mpr (room.store 832#64 24 (by decide)))) rfl (by decide)
        fun code ex => ?_
      x86_steps 2 code ex room [block]
      refine enterSlice savePart saveCode 164 ((linked.changes keep (List.forall_mem_singleton.mpr
        (room.store 832#64 24 (by decide)))).write intoB) rfl (by decide) fun code ex => ?_
      x86_block code 172
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by same_regs [tuckFirstRegs, q3, q5, q12, q13, q14, q15, g1, g2, place, BitVec.add_assoc,
          word], rfl⟩, by simp [tuckHeld, put_apply, block, BitVec.add_assoc, word]⟩
  · simp only [many, decide_false, ↓reduceIte, Bool.false_eq_true]
    x86_steps 1 here ex room [top, block, g1, g2]
    arrive_call [tuckFirstRegs, q3, q5, q12, q13, q14, q15, g1, g2, BitVec.add_comm b, many, place,
      show n ≠ 0 by omega]

/-- The copy returns. -/
theorem tuckFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (many : 1 < n) : BackCode p fs sp vec out count cap
      (tuckFirstRegs g (out + word (24 * count)) n) 6090
      (if n = 0 then 9489 else if n = 1 then 6112 else 6093) (tuckHeld n) := by
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
  intro m b r f body top kept block
  refine enterSlice savePart saveCode 150 body.linked rfl (by decide) fun code ex => ?_
  x86_block code 153
  try x86_norm [block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by
      simp [tuckHeld, put_apply, block, show ¬n ≤ 1 by omega, show n ≠ 0 by omega]⟩

/-- What the registers hold after the copy. For an empty element the code
goes on at another place and has more values at hand. -/
def TuckCopied (_ place stop : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 14 = place + 18446744073709551568#64 ∧ r 2 = place ∧ r 3 = word n ∧
    (n = 0 → r 7 = stop ∧ r 13 = 0#64)

/-- The copy is complete. -/
theorem tuckFirstFinish : SaveFinish 832#64
    (fun n => if n = 0 then 9489 else if n = 1 then 6112 else 6093)
    (fun n => if n = 0 then 9496 else 6119) tuckFirstRegs tuckHeld TuckCopied (fun _ => True) := by
  intro n p m fs sp vec out b g r f count cap body top frame kept held _
  beta_reduce at *
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, -, -, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  obtain ⟨held1, held2, held3⟩ := held
  dsimp only at held1 held2 held3
  split_regs kept tuckFirstRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  by_cases none : n = 0
  · subst none
    obtain ⟨held4, held5⟩ := held2 (by decide)
    simp only [↓reduceIte] at *
    refine enterSlice fewPart fewCode 32 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [frame, held4]
    refine ⟨by dsimp only; decide, _, .refl, by simp [frame], by simp, ⟨by dsimp only; decide,
      rfl, top, fun _ _ => rfl, rfl⟩, ?_⟩
    have at_ : r 14 = out + word (24 * count) + 18446744073709551568#64 := by simpa using q14
    exact ⟨at_, by simp [held5, at_, BitVec.add_assoc], q3,
      fun _ => ⟨by simp [held3 trivial, top, vecAt, stop], q13⟩⟩
  · have pos : 0 < n := Nat.pos_of_ne_zero none
    simp only [none, ↓reduceIte] at *
    by_cases one : n = 1
    · subst one
      obtain ⟨held4, held5⟩ := held2 (by decide)
      simp only [↓reduceIte] at *
      refine enterSlice savePart saveCode 172 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [frame, held4]
      exact ⟨by dsimp only; decide, _, .refl, by simp [frame], by simp, ⟨by dsimp only; decide,
        rfl, top, fun _ _ => rfl, rfl⟩, q14, by simp [held5, q14, BitVec.add_assoc], q3,
        fun no => absurd no (by decide)⟩
    · simp only [one, ↓reduceIte] at *
      refine enterSlice savePart saveCode 153 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [frame, vecAt, last, held1, q3]
      exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
        ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩,
        by simp [put_apply, BitVec.add_assoc], by simp [put_apply], by simp [put_apply, q3],
        fun no => by omega⟩

private def freeRaw := isa_region coreAMD64EvalScript 6161 36
private def freeCode := freeRaw.val
private def freePart : Slice := ⟨6161, freeCode, _, by decide +kernel, freeRaw.property⟩

/-- The code releases the vector unless it is empty. -/
theorem tuckFirstFree : FreeStart 832#64 (fun _ => 6161) 6192 638 (fun _ _ _ => True) := by
  free_start freePart freeCode 0

/-- The code after that. -/
theorem tuckFirstFreed : FreeBack 6192 638 := by
  free_back freePart freeCode 31

end BtcLean.Impl.ISA.X86.Interpreter
