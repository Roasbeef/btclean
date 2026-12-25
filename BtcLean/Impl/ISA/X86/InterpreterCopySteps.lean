import BtcLean.Impl.ISA.X86.InterpreterCopySplit
import BtcLean.Impl.ISA.X86.InterpreterFreeSite
import BtcLean.Impl.ISA.X86.InterpreterPushSite
import BtcLean.Impl.ISA.X86.InterpreterSaveSite
import BtcLean.Impl.ISA.X86.InterpreterShuffle

/-!
  # Running the code of the inlined copies on x86-64

  Each use of the copy constructor has the same steps at another place and
  with other registers. The tactics here run these steps. A proof names the
  slices with the code, the offsets in them and the registers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers that a call keeps, one by one. -/
macro "same_regs " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [calleeSaved, put_apply, $facts,*])

/-- Arrive at a point of the handler with known registers. -/
macro "arrive " top:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, $top,
    by same_regs [$facts,*], rfl⟩, by first | rfl | assumption | simp [word, put_apply, $facts,*]⟩)

/-- Arrive at the entry of a called routine with known registers. -/
macro "arrive_call " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by same_regs [$facts,*]⟩,
    by simp (disch := decide) [put_apply, StackReads.eight, $facts,*]⟩)

/-- The code after the request for a block, up to the next label. -/
macro "got_code " part:ident code:ident at_:num stop:num : tactic => `(tactic| (
  intro m fs sp r g f linked top kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_block code $stop
  try x86_norm [BitVec.add_zero]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, rfl⟩))

/-- The code after the call of the copy, up to the next label. -/
macro "back_code " part:ident code:ident at_:num stop:num : tactic => `(tactic| (
  intro m b r f body top kept block
  refine enterSlice $part $code $at_ body.linked rfl (by decide) fun code ex => ?_
  x86_block code $stop
  try x86_norm [block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by first | rfl | exact block⟩))

/-- Split the values of the registers that a call keeps. -/
macro "split_regs " kept:ident regs:ident : tactic => `(tactic|
  simp only [calleeSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, $regs:ident, put_apply, Nat.reduceEqDiff, ↓reduceIte] at $kept:ident)

/-- The code after the call of the last copy, which also adds the size. -/
macro "back_add " part:ident code:ident at_:num stop:num regs:ident : tactic => `(tactic| (
  intro m b r f body top kept block
  have same := kept
  split_regs same $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := same
  refine enterSlice $part $code $at_ body.linked rfl (by decide) fun code ex => ?_
  x86_block code $stop
  x86_norm [block, q3, q13]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, rfl⟩))

/-- The code from the size test to the request. The registers are `g0` for an
empty element and `g1` otherwise. The null path is in its own slice. -/
macro "request_code " code:ident ex:ident room:ident linked:ident top:ident frame:ident
    short:ident g0:term:max g1:term:max null:ident ncode:ident at_:num own:term:max
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine startSplit (g0 := $g0) (g := $g1)
    (by dsimp only; first | (spot_changes; done) | (move_changes; done))
    (by simp (disch := decide) [put_apply, StackReads.eight, $facts,*])
    (by simp (disch := decide) [put_apply, StackReads.eight, $facts,*])
    (fun zero keep => ?_) fun some => ?_
  · subst zero
    x86_steps 1 $code $ex $room [sizeZero $short, beq_self_eq_true, decide_true, ↓reduceIte]
    refine enterSlice $null $ncode $at_ (($linked).changes keep $own) rfl (by decide)
      fun code ex => ?_
    x86_steps 1 code ex $room [$top:ident]
    arrive $top [$facts,*]
  · x86_steps 3 $code $ex $room [$top:ident, $frame:ident, sizeZero $short, some, decide_false,
      sizePlus $short, Counts.distance, Bool.false_eq_true, ↓reduceIte]
    arrive_call [$facts,*]))

/-- The code with the new block. It copies at most one byte or calls the
copy. -/
macro "copy_code " code:ident ex:ident room:ident linked:ident top:ident block:ident
    from_:ident into:ident write:term:max tail:ident tcode:ident at_:num
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine holdSplit (by dsimp only; first
      | (move_changes; done)
      | (change Changes (StackBlock.spots _ [(_, 24)]) _ _; spot_changes; done))
    (by dsimp only; x86_norm [BitVec.add_zero]) (by dsimp only; x86_norm [BitVec.add_comm])
    (fun few keep => ?_) fun many => ?_
  · simp only [few, decide_true, ↓reduceIte]
    refine enterSlice $tail $tcode $at_ (($linked).changes keep
      (List.forall_mem_singleton.mpr $write)) rfl (by decide) fun code ex => ?_
    refine (Nat.le_one_iff_eq_zero_or_eq_one.mp few).elim (fun zero => ?_) fun one => ?_
    · subst zero
      x86_steps 1 code ex $room [show ((word 0 == 1#64) = false) by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      arrive $top [$facts,*]
    · subst one
      have fromA := $from_ (by decide)
      have intoB := $into (by decide)
      x86_steps 3 code ex $room [show ((word 1 == 1#64) = true) by decide, $block:ident,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      arrive $top [$facts,*]
  · simp only [many, decide_false, ↓reduceIte, Bool.false_eq_true]
    x86_steps 1 $code $ex $room [$top:ident, $block:ident, $facts,*]
    arrive_call [$facts,*]))

/-- Too few elements for a handler that needs more than `k`. The size test is
the second branch or store of the handler. -/
macro "few_code " k:num part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp vec out r f count cap b frame few
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count) (k := $k) (by omega) (by decide)
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, few,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
    by spot_changes⟩))

/-- The start of the first copy to the frame. The handler needs at least `j`
elements, and the code reads the one `j` places below the end. The arguments
after the slices are the slot and the registers. -/
macro "save_first " j:num k:num enter:ident ecode:ident part:ident code:ident at_:num null:ident
    ncode:ident nat_:num slot:term:max g:term:max : tactic => `(tactic| (
  intro p m fs sp vec out head a r f n count cap b _ top frame _ place h0 h1 short
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + $j) (k := $k) (by omega) (by decide)
  have start := back_from (k := $j) place
  have elements := elementCount (count := count + $j) (by omega)
  have found := indexInside (count := count + $j) (j := $j) (by omega) (by decide) (by omega)
  simp only [word, Nat.reduceMul] at start
  simp only [word, BitVec.reduceSub, BitVec.reduceOfNat] at found
  have R := rd count $j (by decide) fits
  have D := far count $j (by decide) fits
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice $enter $ecode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test,
    elements, found, show ¬count + $j ≤ $k by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine enterSlice $part $code $at_ (linked.write (room.store 56#64 8 (by decide))) rfl
    (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, start, h0, h1, foreignField D, foreignFirst D, Counts.distance]
  request_code code ex room linked top frame short ($g r head n) ($g r head n) $null $ncode $nat_
    (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store $slot 24 (by decide))⟩) [frame]))

/-- The start of a copy to the frame that follows another one. The element is
`j` places below the end. The arguments after the slices are the slot and
the registers. -/
macro "save_start " j:num part:ident code:ident at_:num null:ident ncode:ident nat_:num
    slot:term:max g:term:max : tactic => `(tactic| (
  intro p m fs sp vec out head a r f n count cap b _ top frame at_ place h0 h1 short
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have start := back_from (k := $j) place
  have some' := Counts.differ out (n := 24 * (count + $j)) (by omega) (by omega)
  simp only [word, Nat.reduceMul] at start
  have R := rd count $j (by decide) fits
  have D := far count $j (by decide) fits
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, at_, vecAt, first, last, some', Counts.span, Counts.distance,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 code ex room [frame, start, h0, h1, foreignField D, foreignFirst D, Counts.distance]
  request_code code ex room linked top frame short ($g r head n) ($g r head n) $null $ncode $nat_
    (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store $slot 24 (by decide))⟩) [frame]))

/-- The start of a copy to the frame between two others. The code counts the
elements again. -/
macro "save_next " j:num part:ident code:ident at_:num null:ident ncode:ident nat_:num
    slot:term:max g:term:max : tactic => `(tactic| (
  intro p m fs sp vec out head a r f n count cap b _ top frame at_ place h0 h1 short
  obtain ⟨at_, scale⟩ := at_
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have start := back_from (k := $j) place
  have elements := elementCount (count := count + $j) (by omega)
  have found := indexInside (count := count + $j) (j := $j) (by omega) (by decide) (by omega)
  simp only [word, Nat.reduceMul] at start
  simp only [word, BitVec.reduceSub, BitVec.reduceOfNat] at found
  have R := rd count $j (by decide) fits
  have D := far count $j (by decide) fits
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, at_, scale, vecAt, first, last, Counts.span, Counts.distance,
    elements, found, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 code ex room [frame, start, h0, h1, foreignField D, foreignFirst D, Counts.distance]
  request_code code ex room linked top frame short ($g r head n) ($g r head n) $null $ncode $nat_
    (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store $slot 24 (by decide))⟩) [frame]))

/-- The middle of a copy to the frame. -/
macro "save_hold " j:num part:ident code:ident at_:num tail:ident tcode:ident at2:num
    slot:term:max regs:ident : tactic => `(tactic| (
  intro p fs sp vec out head a w g n count cap at_ short frame ok m b r f body top kept block spill
    h0 h1 from_ into
  obtain ⟨linked, room, -, -, -, -, -, -, -, fits, small, rd, -, far, -⟩ := body
  have R := rd count $j (by decide) fits
  have D := far count $j (by decide) fits
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  obtain ⟨g1, g2⟩ := ok
  split_regs kept $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [q3, q5, q12, q13, q14, q15, g1, g2, frame, block, h0, h1,
    foreignField D, foreignFirst D, Counts.distance, sizeFew short]
  copy_code code ex room linked top block from_ into (room.store $slot 24 (by decide)) $tail
    $tcode $at2 [$regs:ident, q3, q5, q12, q13, q14, q15, g1, g2, BitVec.add_comm b]))

/-- The end of a copy to the frame. -/
macro "save_finish " part:ident code:ident at_:num regs:ident : tactic => `(tactic| (
  intro n p m fs sp vec out b g r f count cap body top frame kept block _
  beta_reduce at *
  obtain ⟨linked, room, vecAt, -, -, -, -, -, -, -, -, -, -, -, -⟩ := body
  dsimp only at block
  split_regs kept $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [q3, q13, q14, q15, frame, vecAt, block]
  exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
    ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩, by simp [put_apply]⟩))

/-- The start of a push. The arguments are the number of
stores before the test of the size, the slices with the code, with the
call for a full stack and with the null path, and the registers at the call,
for an empty element and otherwise. -/
macro "push_start " steps:num part:ident code:ident at_:num grow:ident gcode:ident at2:num
    null:ident ncode:ident at3:num gg:term:max g0:term:max g1:term:max : tactic => `(tactic| (
  intro n p m fs sp vec out t r f count cap b top frame at_ h0 h1 short
  beta_reduce at at_ ⊢
  have F := fun some : count < cap => b.frameAway (i := count) (j := 1) (by decide) some
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, fits, small, -, wr, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have test := placeFull (out := out) fits small
  have W := fun some : count < cap => wr count 1 (by decide) some
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  generalize out + word (24 * count) = place at *
  refine roomSplit (fun full => ?_) fun some => ?_
  · subst full
    refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [frame, at_, vecAt, last, stop, test, decide_true, ↓reduceIte]
    refine enterSlice $grow $gcode $at2 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [frame, at_, vecAt, last, stop, top]
    refine ⟨by dsimp only; decide, _, .refl, $gg r sp vec, by simp [put_apply, frame],
      by simp [put_apply, frame], ?_⟩
    first
      | exact ⟨⟨by dsimp only [growEntry]; decide, rfl, by rw [linkSlot_eq]; rfl,
          by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, by simp [put_apply, frame, at_]⟩
      | exact ⟨by simp [put_apply, frame, at_], ⟨by dsimp only [growEntry]; decide, rfl,
          by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩,
          by simp [put_apply, frame, at_]⟩
  · have F := F (lt_of_le_of_ne fits some)
    have W := W (lt_of_le_of_ne fits some)
    have W0 : UserSpan p.writable place 16 := by simpa using W.field 0 16 (by decide)
    have W2 : UserSpan p.writable (place + 16#64) 8 := W.field 16 8 (by decide)
    refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
    x86_steps $steps code ex room [frame, at_, vecAt, last, stop, test, some, decide_false, h0, h1,
      Bool.false_eq_true, ↓reduceIte, Counts.distance, StackReads.beyond F, StackReads.beyondTop F]
    request_code code ex room linked top frame short ($g0 r sp place n) ($g1 r sp place n)
      $null $ncode $at3 (List.forall_mem_cons.mpr ⟨W,
        List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide))⟩) [frame, at_,
        StackReads.beyond F, StackReads.beyondTop F]))

/-- The middle of a push. The facts `ok` about the registers are split in two. -/
macro "push_hold " part:ident code:ident at_:num tail:ident tcode:ident at2:num
    regs:ident : tactic => `(tactic| (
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
  split_regs kept $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [q3, q5, q12, q13, q14, q15, g1, g2, frame, block, spill, h0, h1,
    StackReads.beyond F, StackReads.beyondTop F, Counts.distance, sizeFew short]
  copy_code code ex room linked top block from_ into W $tail
    $tcode $at2 [$regs:ident, q3, q5, q12, q13, q14, q15, g1, g2, BitVec.add_comm b]))

/-- The end of a push. The code writes the end of the contents, saves the old
end of the stack in the frame and writes the new one. -/
macro "push_finish " steps:num part:ident code:ident at_:num regs:ident : tactic => `(tactic| (
  intro p m fs sp vec out b t w g r f count cap body some top frame kept block null ok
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
  split_regs kept $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps $steps code ex room [q3, q13, q14, q15, g1, g2, frame, vecAt, last, block,
    StackReads.beyond F, StackReads.beyondTop F, otherField G, otherFirst G, otherField V,
    otherFirst V, foreignField away, foreignFirst away]
  refine ⟨by dsimp only; decide, _, .refl, _, by simp [put_apply, frame], by simp [put_apply], ?_,
    ?_, ?_, ?_, ?_, by simp [put_apply, q3, q14, q15, g1],
    ⟨by dsimp only; decide, rfl, top, fun j _ => rfl, rfl⟩⟩
  · move_changes
  all_goals x86_norm [otherField V, otherFirst V, foreignField D, foreignFirst D, BitVec.add_zero]))

/-- The end of the last push for an empty element. The code continues in
another slice and skips the release. -/
macro "push_empty " part:ident code:ident at_:num jump:num regs:ident
    part2:ident code2:ident at2:num : tactic => `(tactic| (
  intro p m fs sp vec out b t w g r f count cap body some top frame kept block null ok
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
  split_regs kept $regs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [q3, q13, q14, q15, g1, g2, frame, vecAt, last, block,
    StackReads.beyond F, StackReads.beyondTop F, otherField G, otherFirst G, otherField V,
    otherFirst V, foreignField away, foreignFirst away]
  have zero := null.mp rfl
  refine ⟨⟨r8, w8⟩, ?_⟩
  refine enterSlice $part $code $jump ((linked.write W1).write w8) rfl (by decide)
    fun code ex => ?_
  x86_steps 1 code ex room [BitVec.add_zero]
  refine enterSlice $part2 $code2 $at2 ((linked.write W1).write w8) rfl (by decide)
    fun code ex => ?_
  x86_steps 1 code ex room [q3, zero, beq_self_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, by simp [put_apply, frame], by simp [put_apply], ?_,
    ?_, ?_, ?_, ?_, fun no => no.elim,
    ⟨by dsimp only; decide, rfl, top, fun j _ => rfl, rfl⟩⟩
  · move_changes
  all_goals x86_norm [otherField V, otherFirst V, foreignField D, foreignFirst D, BitVec.add_zero]))

/-- The code after the call that grows the stack, for all pushes but the last.
The given register holds the address of the stack during the call. -/
macro "push_grown " reg:num part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp vec out t g r f n count cap b top frame kept ok h0 null
  have r8 : UserSpan p.readable (vec + 8#64) 8 := b.readVec.field 8 8 (by decide)
  have held := (kept $reg (by decide)).trans ok
  have last := b.last
  have room := b.room
  refine enterSlice $part $code $at_ b.linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [held, last]
  exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
    by simp [put_apply], by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩))

/-- The code after the call that grows the stack, for the last push. It tests
the pointer of the vector. -/
macro "push_grown_last " part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp vec out t g r f n count cap b top frame kept _ h0 null
  have room := b.room
  refine enterSlice $part $code $at_ b.linked rfl (by decide) fun code ex => ?_
  refine (eq_or_ne n 0).elim (fun zero => ?_) fun some => ?_
  · have none := null.mp zero
    subst none
    x86_steps 1 code ex room [frame, h0, zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
      by simp, by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩
  · have wide : (t == 0#64) = false := by simpa using fun none => some (null.mpr none)
    x86_steps 2 code ex room [frame, h0, some, wide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
      by simp [put_apply], by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩))

/-- The release of a vector through its slot in the frame. A null pointer goes
on to the next vector. -/
macro "free_start " part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp t r f n linked room top frame _ h0 h1 null
  beta_reduce
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  refine (eq_or_ne n 0).elim (fun zero => ?_) fun some => ?_
  · have none := null.mp zero
    subst none
    x86_steps 1 code ex room [frame, h0, zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, r, frame, rfl, by dsimp only; decide, rfl, top,
      by same_regs [frame], rfl⟩
  · have wide : (t == 0#64) = false := by simpa using fun none => some (null.mpr none)
    x86_steps 2 code ex room [top, frame, h0, h1, some, wide, Bool.false_eq_true, ↓reduceIte,
      Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, r, frame, rfl,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, rfl, rfl⟩))

/-- The release of the vector whose pointer is in RBX. For an empty vector the
code is already past it. -/
macro "free_first " part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp t r f n linked room top frame at_ h0 h1 null
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  refine (eq_or_ne n 0).elim (fun zero => ?_) fun some => ?_
  · subst zero
    exact ⟨by dsimp only; decide, _, .refl, r, rfl, rfl, by dsimp only; decide, rfl, top,
      fun _ _ => rfl, rfl⟩
  · have at_ := at_ some
    simp only [some, ↓reduceIte]
    refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame, at_, h0, h1, Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, r, frame, rfl,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by same_regs [frame, at_]⟩, rfl, rfl⟩))

/-- The jump after the release. -/
macro "free_back " part:ident code:ident at_:num : tactic => `(tactic| (
  intro p m fs sp r f linked top
  refine enterSlice $part $code $at_ linked rfl (by decide) fun code ex => ?_
  x86_block code
  x86_norm [BitVec.add_zero]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩))

end BtcLean.Impl.ISA.X86.Interpreter
