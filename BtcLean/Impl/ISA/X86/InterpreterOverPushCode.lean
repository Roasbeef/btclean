import BtcLean.Impl.ISA.X86.InterpreterOverSaveCode

/-!
  # The push of OP_OVER on x86-64

  OP_OVER then pushes the vector in the frame. A full stack grows through a
  call. At the end the handler releases the vector.

  Checked claims:
  * The machine steps of each part of the push.
  * The machine steps before and after the release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreAMD64EvalScript 20051 219
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨20051, pushCode, _, by decide +kernel, pushRaw.property⟩

private def emptyRaw := isa_region coreAMD64EvalScript 20300 67
private def emptyCode := emptyRaw.val
private def emptyPart : Slice := ⟨20300, emptyCode, _, by decide +kernel, emptyRaw.property⟩

private def singleRaw := isa_region coreAMD64EvalScript 20395 17
private def singleCode := singleRaw.val
private def singlePart : Slice := ⟨20395, singleCode, _, by decide +kernel, singleRaw.property⟩

/-- The code compares the end of the stack with the end of its block. -/
theorem overSecond : PushStart 768#64 overReady 20161 20158 20082
    (fun vec place stop n r => r 3 = place ∧ r 14 = word n ∧
      if n = 0 then r 0 = 0 ∧ r 2 = stop else r 0 = vec)
    (fun _ _ => True) (fun place n _ g => g 3 = place ∧ g 14 = word n) := by
  intro n p m fs sp vec out t r f count cap b top frame at_ h0 h1 short
  beta_reduce at at_ ⊢
  have F := fun some : count < cap => b.frameAway (i := count) (j := 1) (by decide) some
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, fits, small, -, wr, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have test := placeFull (out := out) fits small
  have W := fun some : count < cap => wr count 1 (by decide) some
  obtain ⟨a3, a14, at_⟩ := at_
  generalize out + word (24 * count) = place at *
  refine (eq_or_ne n 0).elim (fun zero => ?_) fun more => ?_
  · subst zero
    obtain ⟨a0, a2⟩ := at_
    refine roomSplit (fun full => ?_) fun some => ?_
    · subst full
      refine enterSlice emptyPart emptyCode 0 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [a3, a2, test, decide_true, ↓reduceIte]
      refine enterSlice pushPart pushCode 6 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [frame, vecAt, top, a3]
      exact ⟨by dsimp only; decide, _, .refl, put r 13 (sp + 768#64), by simp [put_apply, frame],
        by simp [put_apply], ⟨by dsimp only [growEntry]; decide, rfl,
          by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩,
          by simp [put_apply, frame, a3]⟩
    · have F := F (lt_of_le_of_ne fits some)
      have W := W (lt_of_le_of_ne fits some)
      have W0 : UserSpan p.writable place 16 := by simpa using W.field 0 16 (by decide)
      have W2 : UserSpan p.writable (place + 16#64) 8 := W.field 16 8 (by decide)
      refine enterSlice emptyPart emptyCode 0 linked rfl (by decide) fun code ex => ?_
      x86_steps 4 code ex room [a3, a2, a0, test, some, decide_false, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, Bool.not_true]
      refine startSplit (g0 := r) (g := r)
        (by dsimp only; move_changes)
        (by simp [a3, a14]) (by simp [a3, a14]) (fun _ keep => ?_) fun no => absurd rfl no
      x86_steps 1 code ex room [top]
      arrive top [a3]
  · simp only [more, ↓reduceIte] at at_
    simp only [overReady, more, ↓reduceIte]
    refine roomSplit (fun full => ?_) fun some => ?_
    · subst full
      refine enterSlice pushPart pushCode 0 linked rfl (by decide) fun code ex => ?_
      x86_steps 2 code ex room [frame, at_, a3, vecAt, stop, test, top, decide_true,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      exact ⟨by dsimp only; decide, _, .refl, put r 13 (sp + 768#64), by simp [put_apply, frame],
        by simp [put_apply], ⟨by dsimp only [growEntry]; decide, rfl,
          by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩,
          by simp [put_apply, frame, a3]⟩
    · have F := F (lt_of_le_of_ne fits some)
      have W := W (lt_of_le_of_ne fits some)
      have W0 : UserSpan p.writable place 16 := by simpa using W.field 0 16 (by decide)
      have W2 : UserSpan p.writable (place + 16#64) 8 := W.field 16 8 (by decide)
      refine enterSlice pushPart pushCode 0 linked rfl (by decide) fun code ex => ?_
      x86_steps 3 code ex room [frame, at_, a3, a14, stop, test, some, decide_false,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine startSplit (g0 := r) (g := put r 13 (sp + 768#64))
        (by dsimp only; move_changes)
        (by simp [a3, a14, frame]) (by simp [put_apply, a3, a14, frame])
        (fun no => absurd no more) fun _ => ?_
      x86_steps 1 code ex room [top]
      arrive_call [frame, a14]

/-- The registers of the push. -/
def overSecondRegs (g : Nat → Word) (t : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put (put g 13 t) 14 (word n)

/-- The copy of the vector starts. -/
theorem overSecondHold : PushHold 768#64 20161 20222 (fun n => if n = 0 then 20343 else 20228)
    (fun place n _ g => g 3 = place ∧ g 14 = word n) overSecondRegs
      (fun n b t => t.regs 1 = b + word n) := by
  intro p fs sp vec out t w g n count cap some short frame ok m b r f body top kept block spill
    h0 h1 from_ into
  have F := body.frameAway (i := count) (j := 1) (by decide) some
  have W := body.write count 1 (by decide) some
  have room := body.room
  have linked := body.linked
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  generalize out + word (24 * count) = place at *
  have W0 : UserSpan p.writable place 16 := by simpa using W.field 0 16 (by decide)
  have W2 : UserSpan p.writable (place + 16#64) 8 := W.field 16 8 (by decide)
  obtain ⟨g1, g2⟩ := ok
  simp only [calleeSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice pushPart pushCode 110 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [q3, q5, q14, g1, g2, frame, block, h0, h1,
    StackReads.beyond F, StackReads.beyondTop F, Counts.distance, sizeFew short]
  refine holdSplit (by dsimp only; move_changes)
    (by dsimp only; x86_norm [BitVec.add_zero]) (by dsimp only; x86_norm [BitVec.add_comm])
    (fun few keep => ?_) fun many => ?_
  · simp only [few, decide_true, ↓reduceIte]
    refine enterSlice emptyPart emptyCode 41 (linked.changes keep
      (List.forall_mem_singleton.mpr W)) rfl (by decide) fun code ex => ?_
    refine (Nat.le_one_iff_eq_zero_or_eq_one.mp few).elim (fun zero => ?_) fun one => ?_
    · subst zero
      x86_steps 1 code ex room [show ((word 0 == 1#64) = false) by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      arrive top [overSecondRegs, q3, q5, q12, q13, q14, q15, g1, g2, block]
    · subst one
      have fromA := from_ (by decide)
      have intoB := into (by decide)
      x86_steps 1 code ex room [show ((word 1 == 1#64) = true) by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      refine enterSlice singlePart singleCode 0 (linked.changes keep
        (List.forall_mem_singleton.mpr W)) rfl (by decide) fun code ex => ?_
      x86_steps 2 code ex room [block, BitVec.add_zero]
      arrive top [overSecondRegs, q3, q5, q12, q13, q14, q15, g1, g2]
  · simp only [many, decide_false, ↓reduceIte, Bool.false_eq_true]
    x86_steps 1 code ex room [top, block, q3, q5, q14, g1, g2]
    arrive_call [overSecondRegs, q3, q5, q12, q13, q14, q15, g1, g2]

/-- The new block for the vector. -/
theorem overSecondGot (p : Permissions) : GotCode p 20158 20161 := by
  got_code pushPart pushCode 107 110

/-- The copy of the vector returns. -/
theorem overSecondBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (overSecondRegs g t n) 20222 (if n = 0 then 20343 else 20228)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  intro m b r f body top kept block
  have q14 : r 14 = word n := kept 14 (by decide)
  refine enterSlice pushPart pushCode 171 body.linked rfl (by decide) fun code ex => ?_
  x86_block code 177
  x86_norm [block, q14]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, rfl⟩

/-- The vector is on the stack. -/
theorem overSecondFinish : PushFinish (fun n => if n = 0 then 20343 else 20228)
    (fun n => if n = 0 then 638 else 20098) (fun place n _ g => g 3 = place ∧ g 14 = word n)
    overSecondRegs (fun n b t => t.regs 1 = b + word n) (fun _ t n r => n ≠ 0 → r 13 = t) := by
  intro n p m fs sp vec out b t w g r f count cap body some top frame kept block null ok
  dsimp only at block
  beta_reduce at *
  have F := body.frameAway (i := count) (j := 1) (by decide) some
  have D := body.away count 1 (by decide) some
  have W := body.write count 1 (by decide) some
  have V := body.apart count 1 (by decide) some
  have G : DisjointRead (out + word (24 * count)) (24 * 1) vec 24 :=
    (Apart.of_reads (r := (out + word (24 * count), 24 * 1)) V).symm.reads
  obtain ⟨linked, room, vecAt, read, write, away, first, last, -, -, -, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  generalize out + word (24 * count) = place at *
  have W1 : UserSpan p.writable (place + 8#64) 8 := W.field 8 8 (by decide)
  obtain ⟨g1, g2⟩ := ok
  split_regs kept overSecondRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  rcases eq_or_ne n 0 with rfl | more
  · have zero := null.mp rfl
    refine enterSlice emptyPart emptyCode 43 linked rfl (by decide) fun code ex => ?_
    x86_steps 2 code ex room [q3, q13, q14, q15, g1, frame, vecAt, last, block,
      StackReads.beyond F, StackReads.beyondTop F, otherField G, otherFirst G, otherField V,
      otherFirst V, foreignField away, foreignFirst away]
    refine ⟨⟨r8, w8⟩, ?_⟩
    refine enterSlice emptyPart emptyCode 62 ((linked.write W1).write w8) rfl (by decide)
      fun code ex => ?_
    x86_steps 1 code ex room [BitVec.add_zero]
    refine enterSlice pushPart pushCode 38 ((linked.write W1).write w8) rfl (by decide)
      fun code ex => ?_
    x86_steps 1 code ex room [q13, zero, beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, by simp [put_apply, frame], by simp [put_apply],
      ?_, ?_, ?_, ?_, ?_, fun no => no.elim,
      ⟨by dsimp only; decide, rfl, top, fun j _ => rfl, rfl⟩⟩
    · move_changes
    all_goals x86_norm [otherField V, otherFirst V, foreignField D, foreignFirst D,
      BitVec.add_zero]
  · simp only [more, ↓reduceIte]
    refine enterSlice pushPart pushCode 177 linked rfl (by decide) fun code ex => ?_
    x86_steps 4 code ex room [q3, q13, q14, q15, g1, frame, vecAt, last, block,
      StackReads.beyond F, StackReads.beyondTop F, otherField G, otherFirst G, otherField V,
      otherFirst V, foreignField away, foreignFirst away]
    refine ⟨by dsimp only; decide, _, .refl, _, by simp [put_apply, frame], by simp [put_apply],
      ?_, ?_, ?_, ?_, ?_, by simp [put_apply, q13],
      ⟨by dsimp only; decide, rfl, top, fun j _ => rfl, rfl⟩⟩
    · move_changes
    all_goals x86_norm [otherField V, otherFirst V, foreignField D, foreignFirst D,
      BitVec.add_zero]

/-- The vector is on a larger stack. -/
theorem overSecondGrown : PushGrown 768#64 20082 (fun n => if n = 0 then 638 else 20098)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 13 = t) := by
  intro p m fs sp vec out t g r f n count cap b top frame kept _ h0 null
  have room := b.room
  refine enterSlice pushPart pushCode 31 b.linked rfl (by decide) fun code ex => ?_
  refine (eq_or_ne n 0).elim (fun zero => ?_) fun some => ?_
  · have none := null.mp zero
    subst none
    x86_steps 1 code ex room [frame, h0, zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
      by simp, by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩
  · have wide : (t == 0#64) = false := by simpa using fun none => some (null.mpr none)
    x86_steps 1 code ex room [frame, h0, some, wide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
      by simp [put_apply], by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩

/-- The code releases the vector unless it is empty. -/
theorem overFirstFree : FreeStart 768#64 (fun n => if n = 0 then 638 else 20098) 20116 638
    (fun t n r => n ≠ 0 → r 13 = t) := by
  free_first pushPart pushCode 47

/-- The code after that. -/
theorem overFirstFreed : FreeBack 20116 638 := by
  free_back pushPart pushCode 65

end BtcLean.Impl.ISA.X86.Interpreter
