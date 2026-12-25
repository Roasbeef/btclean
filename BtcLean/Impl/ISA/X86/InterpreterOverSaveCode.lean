import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The copy of OP_OVER on x86-64

  OP_OVER first copies the second element to a vector in the frame. The code
  for an empty element, for one byte and for more bytes is merged with the
  code of the push in different ways.

  Checked claims:
  * Too few elements lead to the exit for a missing operand.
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

private def enterRaw := isa_region coreAMD64EvalScript 5858 68
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨5858, enterCode, _, by decide +kernel, enterRaw.property⟩

private def saveRaw := isa_region coreAMD64EvalScript 19900 228
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨19900, saveCode, _, by decide +kernel, saveRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 20270 125
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨20270, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- Too few elements for OP_OVER. -/
theorem overFew : FewCode 5858 10067 1 := by
  few_code 1 enterPart enterCode 0

/-- The code finds the second element and asks for a block. -/
theorem overFirst : SaveStart 768#64 2 2 5858 19960 19957 (fun _ _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_first 2 1 enterPart enterCode savePart saveCode 0 savePart saveCode 221 768#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The place where the code writes the end of the copied contents. -/
def overSaved (n : Nat) : Nat := if n = 0 then 20270 else if n = 1 then 20034 else 20023

/-- The place after that. -/
def overReady (n : Nat) : Nat := if n = 0 then 20300 else 20051

/-- The registers of the copy of the second element. For one byte the code has
already read the end of the stack. -/
def overFirstRegs (g : Nat → Word) (place : Word) (n : Nat) (b : Word) : Nat → Word :=
  if n = 0 then put g 13 (b + word n)
  else if n = 1 then put (put (put g 13 (b + word n)) 3 place) 14 (word n)
  else put (put g 13 (b + word n)) 14 (word n)

/-- What the code uses after the copy. For an empty element it tests the flags
of the comparison of the size with one again. -/
def overCopied (n : Nat) (b : Word) (t : State) : Prop :=
  t.regs 1 = b ∧ (n = 0 → t.regs 0 = 0 ∧ t.flags = .compare true 0#64 1#64)

/-- The copy of the second element starts. -/
theorem overFirstHold : SaveHold 768#64 2 19960 20020 overSaved
    (fun head n g => g 3 = head ∧ g 13 = word n) overFirstRegs overCopied := by
  intro p fs sp vec out head a w g n count cap at_ short frame ok m b r f body top kept block spill
    h0 h1 from_ into
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, fits, small, rd, -, far, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have R := rd count 2 (by decide) fits
  have D := far count 2 (by decide) fits
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  obtain ⟨g1, g2⟩ := ok
  simp only [calleeSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 60 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [q3, q5, q12, q13, q14, q15, g1, g2, frame, block, h0, h1,
    foreignField D, foreignFirst D, Counts.distance, sizeFew short]
  refine holdSplit (by
      dsimp only
      change Changes (StackBlock.spots _ [(_, 24)]) _ _
      spot_changes)
    (by dsimp only; x86_norm [BitVec.add_zero]) (by dsimp only; x86_norm [BitVec.add_comm])
    (fun few keep => ?_) fun many => ?_
  · simp only [few, decide_true, ↓reduceIte]
    refine (Nat.le_one_iff_eq_zero_or_eq_one.mp few).elim (fun zero => ?_) fun one => ?_
    · subst zero
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by simp [calleeSaved, put_apply, overFirstRegs, q3, q5, q12, q14, q15, g1,
          BitVec.add_comm b], rfl⟩, by simp [put_apply, block], fun _ => by simp [put_apply, word]⟩
    · subst one
      refine enterSlice bytePart byteCode 0 (linked.changes keep
        (List.forall_mem_singleton.mpr (room.store 768#64 24 (by decide)))) rfl (by decide)
        fun code ex => ?_
      have fromA := from_ (by decide)
      have intoB := into (by decide)
      x86_steps 3 code ex room [show ((word 1 == 1#64) = true) by decide, block, q5, frame, vecAt,
        last, stop, foreignField away, foreignFirst away, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
        by simp [calleeSaved, put_apply, overFirstRegs, q5, q12, q15,
          BitVec.add_comm b, word], by rfl⟩, by simp [put_apply, block], fun no => by simp at no⟩
  · have no0 : n ≠ 0 := by omega
    have no1 : n ≠ 1 := by omega
    simp only [many, decide_false, ↓reduceIte, Bool.false_eq_true]
    x86_steps 1 code ex room [top, block, q3, q5, q12, q13, q14, q15, g1, g2]
    arrive_call [overFirstRegs, no0, no1, q3, q5, q12, q13, q14, q15, g1, g2, BitVec.add_comm b]

/-- The new block for the second element. -/
theorem overFirstGot (p : Permissions) : GotCode p 19957 19960 := by
  got_code savePart saveCode 57 60

/-- The copy of the second element returns. -/
theorem overFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (more : 1 < n) : BackCode p fs sp vec out count cap
      (overFirstRegs g (out + word (24 * count)) n) 20020 (overSaved n) (overCopied n) := by
  have no0 : n ≠ 0 := by omega
  have no1 : n ≠ 1 := by omega
  simp only [overSaved, no0, no1, ↓reduceIte]
  intro m b r f body top kept block
  refine enterSlice savePart saveCode 120 body.linked rfl (by decide) fun code ex => ?_
  x86_block code 123
  x86_norm [block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, rfl, fun no => absurd no no0⟩

/-- The copy of the second element is complete. -/
theorem overFirstFinish : SaveFinish 768#64 overSaved overReady overFirstRegs overCopied
    (fun vec place stop n r => r 3 = place ∧ r 14 = word n ∧
      if n = 0 then r 0 = 0 ∧ r 2 = stop else r 0 = vec) (fun _ => True) := by
  intro n p m fs sp vec out b g r f count cap body top frame kept block _
  obtain ⟨linked, room, vecAt, read, -, away, -, last, stop, -, -, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  obtain ⟨block, flags⟩ := block
  dsimp only at block flags
  rcases eq_or_ne n 0 with rfl | some
  · obtain ⟨r0, rfl⟩ := flags rfl
    refine enterSlice bytePart byteCode 0 linked rfl (by decide) fun code ex => ?_
    x86_steps 2 code ex room [frame, vecAt, last, stop, block, r0]
    exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
      ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, by simp⟩, 
        by simp [put_apply, r0]⟩
  · rcases eq_or_ne n 1 with rfl | more
    · simp only [calleeSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, overFirstRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte, some] at kept
      obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
      refine enterSlice savePart saveCode 134 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [q3, q13, q14, q15, frame, vecAt, block]
      exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
        ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩, by simp [put_apply, q3, q14]⟩
    · simp only [calleeSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, overFirstRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte, some, more] at kept
      obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
      simp only [overSaved, overReady, some, more, ↓reduceIte]
      refine enterSlice savePart saveCode 123 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [q3, q13, q14, q15, frame, vecAt, block, last]
      exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
        ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩, by simp [put_apply, q14]⟩

end BtcLean.Impl.ISA.X86.Interpreter
