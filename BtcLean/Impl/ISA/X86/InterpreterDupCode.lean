import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.InterpreterPushCode

/-!
  # The code of DUP on x86-64

  The handler copies the top element to a temporary vector in the frame.
  It then pushes a copy of that vector and releases the vector.

  Checked claims:
  * The machine steps before and after each call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b : Word} {r : Nat → Word}
  {f : Flags} {n count : Nat}

/-- The end of a stack with a top element is not its start. -/
theorem end_differs {head : Word} (at_ : head = out + word (24 * count)) (small : count ≤ 8000511) :
    (head + 24#64 == out) = false ∧ (head + (24#64 + -out) == 0#64) = false ∧
      head + (24#64 + -out) = word (24 * (count + 1)) := by
  have sum : head + 24#64 = out + word (24 * (count + 1)) := by
    rw [at_, BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add (24 * count) 24)
  have size : head + (24#64 + -out) = word (24 * (count + 1)) := by
    rw [← BitVec.add_assoc, sum, ← BitVec.sub_eq_add_neg, Counts.span]
  refine ⟨sum ▸ Counts.differ out (by omega) (by omega), ?_, size⟩
  rw [size]
  simpa using Counts.differ 0#64 (n := 24 * (count + 1)) (by omega) (by omega)

/-- The place of the top header, from the size of the stack. -/
theorem end_cancels (out head x : Word) :
    out + (head + (24#64 + (-out + x))) = head + (24#64 + x) := by
  bv_omega

/-- The top element is found. A nonempty one needs a block. -/
theorem dupEnter {head : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (away : Apart (sp - BitVec.ofNat 64 65760, 67616)
      (head, 24)) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 6656, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(736#64, 24)]) m heap ∧
      if n = 0 then t.pc = evalEntry + 6752 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = put (put r 3 0) 13 head j) ∧ t.regs 1 = 0 ∧ t.mem = heap
      else Calling sp fs (put (put r 3 (word n)) 13 head) heap (HeapService.new).base
        (evalEntry + 6749) t ∧ t.regs 7 = word n) := by
  have full := linked
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6656 = Piece.dup.base + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 24 := away.reads
  have f8 := low.field 8 8 (by decide)
  have f0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 8 := by
    simpa using low.field 0 8 (by decide)
  x86_steps 3 linked ex room [top, frame, vecAt, first, last, some, long, begin_, end_,
    end_cancels, Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance]
  have built : Changes (spots sp [(736#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 736#64) 0#64) (sp + 744#64) 0#64)
        (sp + 752#64) 0#64) := by spot_changes
  have wide : ∀ q ∈ spots sp [(736#64, 24)], UserSpan p.writable q.1 q.2 :=
    List.forall_mem_singleton.mpr (room.store 736#64 24 (by decide))
  by_cases none : n = 0
  · subst none
    rw [show (word 0) = 0#64 from rfl, BitVec.add_zero] at *
    x86_steps 2 linked ex room [top, frame, beq_self_eq_true, ↓reduceIte]
    refine enterPiece .tail 134 (full.changes built wide) (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 1 code exT room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, top, ?_, rfl,
      rfl⟩
    simp [calleeSaved, put_apply]
  · have plus : decide ((word n).toInt < 0) = false := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega)]
      exact decide_eq_false (by omega)
    x86_steps 4 linked ex room [top, frame, Counts.differ a (n := n) (by omega) (by omega), plus,
      Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte]
    simp only [none, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide,
      rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The new block goes to another register. -/
theorem dupMoved (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 6749, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 6752 ∧ t.fsBase = fs ∧ t.regs 1 = r 0 ∧
      (∀ j, j ≠ 1 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6749 = Piece.dup.base + 93 by decide]
  x86_block linked 96
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j ne => by simp [put_apply, ne], rfl⟩

/-- The code compares the end of the stack with the end of its block here. An
empty element takes another path. -/
def dupTest (n : Nat) : Word := if n = 0 then evalEntry + 9697 else evalEntry + 6841

/-- The registers at that test. -/
def Tested (fs sp vec : Word) (n : Nat) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = dupTest n ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
  t.regs 12 = r 12 ∧ t.regs 14 = word n ∧ (n = 0 → t.regs 0 = 0) ∧
  t.regs 3 = readLE m (vec + 8#64) 8 ∧ t.regs 7 = readLE m (vec + 16#64) 8

/-- The temporary vector gets its block, and the copy starts. A single byte
is copied without a call. -/
theorem dupHold {head : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 3 = word n) (block : r 1 = b)
    (at_ : r 13 = head) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24)
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (source : UserSpan p.readable head 24) (away : Apart (sp - BitVec.ofNat 64 65760, 67616)
      (head, 24)) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520)
    (from_ : n ≠ 0 → UserSpan p.readable a 1) (into : n ≠ 0 → UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 6752, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(736#64, 24)]) m heap ∧ readLE heap (sp + 736#64) 8 = b ∧
      readLE heap (sp + 752#64) 8 = b + word n ∧
      if n = 0 then Tested fs sp vec n r m t ∧ t.mem = storeLE 8 heap (sp + 744#64) b
      else if n = 1 then Tested fs sp vec n r m t ∧
        t.mem = storeLE 8 (storeLE 1 heap b (readLE heap a 1)) (sp + 744#64) (b + 1#64)
      else Calling sp fs (put (put r 3 (b + word n)) 14 (word n)) heap (HeapService.move).base
          (evalEntry + 6813) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have full := linked
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6752 = Piece.dup.base + 96 by decide]
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 24 := away.reads
  have f8 := low.field 8 8 (by decide)
  have f0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 8 := by
    simpa using low.field 0 8 (by decide)
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have v8 := lowVec.field 8 8 (by decide)
  have v16 := lowVec.field 16 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have cond : decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n ≤ 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
      Counts.value (by omega)]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  x86_steps 3 linked ex room [top, frame, size, block, at_, begin_, end_, cond,
    StackReads.foreign f8, StackReads.foreign f0, Counts.span, Counts.distance]
  have built : Changes (spots sp [(736#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 752#64) (word n + b)) (sp + 736#64) b)
        (sp + 744#64) b) := by spot_changes
  have wide : ∀ q ∈ spots sp [(736#64, 24)], UserSpan p.writable q.1 q.2 :=
    List.forall_mem_singleton.mpr (room.store 736#64 24 (by decide))
  have now := full.changes built wide
  by_cases few : n ≤ 1
  · simp only [few, decide_true, ↓reduceIte]
    refine enterPiece .mid 0 now (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl
    · rw [show word 0 = 0#64 from rfl, BitVec.zero_add] at code ⊢
      x86_steps 2 code exT room [top, frame, vecAt, StackReads.foreign v8,
        StackReads.foreign v16, block] 34
      refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_, ?_,
        ⟨by dsimp only [dupTest]; decide, rfl, top, frame, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl⟩
      · spot_changes
      · x86_norm [block]
      · x86_norm [block]
    · have fromA := from_ (by decide)
      have intoB := into (by decide)
      x86_steps 1 code exT room [top, frame, vecAt, StackReads.foreign v8,
        StackReads.foreign v16, block] 34
      x86_steps 1 code exT room [top, frame, vecAt, StackReads.foreign v8,
        StackReads.foreign v16, block] 34
      x86_steps 1 code exT room [top]
      refine enterPiece .dup 175 (now.changes storeLE_changes
        (List.forall_mem_singleton.mpr intoB)) (by decide) fun code exD => ?_
      simp only [Piece.image] at code exD
      x86_steps 1 code exD room [top, frame, block] 185
      refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_,
        ⟨by dsimp only [dupTest]; decide, rfl, top, frame, rfl, rfl, nofun, rfl, rfl⟩, ?_⟩
      · x86_norm [block]
      · x86_norm [block, BitVec.add_comm b]
      · rfl
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top]
    simp only [show ¬n = 0 by omega, show ¬n = 1 by omega, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply, BitVec.add_comm b]⟩, block, rfl, rfl⟩
    · x86_norm [block]
    · x86_norm [block, BitVec.add_comm b]
    · dsimp only [HeapService.base]; decide

/-- memmove has filled the temporary vector. -/
theorem dupHeld (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = word n) (block : r 0 = b)
    (pos : n ≠ 0) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24)
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24)) :
    CheckedArrives p ⟨evalEntry + 6813, r, f, m, fs⟩ (fun t =>
      Tested fs sp vec n r m t ∧ t.mem = storeLE 8 m (sp + 744#64) (b + word n)) := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6813 = Piece.dup.base + 157 by decide]
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have v8 := lowVec.field 8 8 (by decide)
  have v16 := lowVec.field 16 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  x86_steps 2 linked ex room [top, frame, size, block, vecAt] 175 185
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by simp only [dupTest, pos, ↓reduceIte]; decide, rfl, top, frame, rfl, size,
      fun none => absurd none pos, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
