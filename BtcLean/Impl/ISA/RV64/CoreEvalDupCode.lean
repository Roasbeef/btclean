import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppending
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSite

/-!
  # The code of DUP on RV64

  The handler copies the top element to a temporary vector in the frame.
  It then pushes a copy of that vector and releases the vector.

  Checked claims:
  * The machine steps of the first copy, before and after each call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out a b head : Word} {r : Nat → Word}
  {n count : Nat}

/-- Show that stores to the header in the frame change only this header. -/
local macro "dup_spots" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)))

/-- The end of a stack with a top element is not its start. -/
theorem end_differs (at_ : head = out + word (24 * count)) (small : count ≤ 8000511) :
    (head + 24#64 == out) = false ∧ (head + (24#64 + -out) == 0#64) = false ∧
      head + (24#64 + -out) = word (24 * (count + 1)) := by
  have sum : head + 24#64 = out + word (24 * (count + 1)) := by
    rw [at_, BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add (24 * count) 24)
  have size : head + (24#64 + -out) = word (24 * (count + 1)) := by
    rw [← BitVec.add_assoc, sum, ← BitVec.sub_eq_add_neg, X86.Counts.span]
  refine ⟨sum ▸ X86.Counts.differ out (by omega) (by omega), ?_, size⟩
  rw [size]
  simpa using X86.Counts.differ 0#64 (n := 24 * (count + 1)) (by omega) (by omega)

/-- The place of the top header, from the size of the stack. -/
theorem end_cancels (out head x : Word) :
    out + (head + (24#64 + (-out + x))) = head + (24#64 + x) := by
  bv_omega

/-- The top element is found. A nonempty one needs a block. -/
theorem dupEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n)
    (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 4600, r, m⟩ (fun t =>
      Changes (spots E.sp [(648#64, 24)]) m t.mem ∧ EvalHold E t.regs ∧
      Regs [(8, head), (20, word n)] t.regs ∧
      if n = 0 then t.pc = evalEntry + 4674 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 4672 ∧ t.regs 10 = word n) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have whole := linked
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 4600 = Piece.dup.base + 0 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have wide : ∀ q ∈ spots E.sp [(648#64, 24)], Span p.writable q.1 q.2 :=
    List.forall_mem_singleton.mpr (room.own 648#64 24 (by decide))
  rv_steps 1 linked ex room [r2, r9, first, last, some, long, begin_, end_, end_cancels, bne,
    X86.Counts.span, X86.Counts.distance]
  by_cases none : n = 0
  · subst none
    have zero : a + word 0 = a := BitVec.add_zero a
    rv_steps 6 linked ex room [r2, r9, some, long, begin_, end_, zero, end_cancels,
      beq_self_eq_true, bne]
    have built : Changes (spots E.sp [(648#64, 24)]) m
        (storeLE 8 (storeLE 8 (storeLE 8 m (E.sp + 648#64) 0#64) (E.sp + 656#64) 0#64)
          (E.sp + 664#64) 0#64) := by dup_spots
    refine enterPiece .mid 686 (whole.changes built wide) (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    rv_steps 1 code exT room [r2]
    exact ⟨_, .refl, by rv_spots, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply], by dsimp only; decide, rfl⟩
  · have plus := signedNonneg (n := n) (by omega)
    have differ := X86.Counts.differ a (n := n) (by omega) (by omega)
    rv_steps 4 linked ex room [r2, r9, some, long, begin_, end_, differ, end_cancels, plus,
      X86.Counts.distance, X86.Counts.span, none, bne]
    rv_steps 3 linked ex room [plus, differ, bne, X86.Counts.distance, X86.Counts.span]
    exact ⟨_, .refl, by rv_spots, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- operator new returns the block. -/
theorem dupMoved (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 4672, r, m⟩ fun t =>
      t = ⟨evalEntry + 4674, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 4672 = Piece.dup.base + 72 by decide,
    show evalEntry + 4674 = Piece.dup.base + 74 by decide]
  rv_steps 1 linked ex linked [] 74
  exact ⟨_, .refl, rfl⟩

/-- The code compares the end of the stack with the end of its block here. An
empty element takes another path. -/
def dupTest (n : Nat) : Word := if n = 0 then evalEntry + 12742 else evalEntry + 4732

/-- The registers at that test. -/
def Tested (E : EvalCall) (n : Nat) (m : Memory) (t : State) : Prop :=
  t.pc = dupTest n ∧ EvalHold E t.regs ∧ t.regs 20 = word n ∧ (n = 0 → t.regs 14 = 0) ∧
    t.regs 26 = readLE m (E.vec + 8#64) 8 ∧ t.regs 13 = readLE m (E.vec + 16#64) 8

/-- memmove has filled the temporary vector. -/
theorem dupHeld (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) (size : r 20 = word n)
    (block : r 10 = b) (pos : n ≠ 0) :
    CheckedArrives p ⟨evalEntry + 4718, r, m⟩ (fun t =>
      Tested E n m t ∧ t.mem = storeLE 8 m (E.sp + 656#64) (b + word n)) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 4718 = Piece.dup.base + 118 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  rv_steps 1 linked ex room [r2, r9, size, block] 132
  exact ⟨_, .refl, ⟨by simp only [dupTest, pos, ↓reduceIte]; decide,
    hold.keep (by simp [evalKept, put_apply]), size, fun none => absurd none pos, rfl, rfl⟩, rfl⟩

/-- The temporary vector gets its block, and the copy starts. A single byte
is copied without a call. -/
theorem dupHold (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (size : r 20 = word n) (block : r 15 = b) (at_ : r 8 = head)
    (awayVec : Apart E.range (E.vec, 24)) (source : Span p.readable head 24)
    (headEven : head.toNat % 8 = 0) (away : Apart E.range (head, 24)) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520)
    (from_ : n ≠ 0 → DataAccess p.readable a 1) (into : n ≠ 0 → DataAccess p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 4674, r, m⟩ (fun t => ∃ heap,
      Changes (spots E.sp [(648#64, 24)]) m heap ∧ readLE heap (E.sp + 648#64) 8 = b ∧
      readLE heap (E.sp + 664#64) 8 = b + word n ∧
      if n = 0 then Tested E n m t ∧ t.mem = storeLE 8 heap (E.sp + 656#64) b
      else if n = 1 then Tested E n m t ∧
        t.mem = storeLE 8 (storeLE 1 heap b (readLE heap a 1)) (E.sp + 656#64) (b + 1#64)
      else EvalHold E t.regs ∧ t.regs 20 = word n ∧ t.mem = heap ∧
        t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 4718 ∧ t.regs 10 = b ∧
        t.regs 11 = a ∧ t.regs 12 = word n) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have whole := linked
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 4674 = Piece.dup.base + 74 by decide]
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v16 := field_access read even 16#64 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have low : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 head 24 := away.reads
  have f8 := low.field 8 8 (by decide)
  have f0 : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 head 8 := by
    simpa using low.field 0 8 (by decide)
  have lowVec : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 24 := awayVec.reads
  have w8 := lowVec.field 8 8 (by decide)
  have w16 := lowVec.field 16 8 (by decide)
  have cond := signedOver (n := n) (k := 1) (by omega) (by omega)
  have wide : ∀ q ∈ spots E.sp [(648#64, 24)], Span p.writable q.1 q.2 :=
    List.forall_mem_singleton.mpr (room.own 648#64 24 (by decide))
  rv_steps 4 linked ex room [r2, r9, size, block, at_, begin_, end_, cond, StackReads.foreign f8,
    StackReads.foreign f0, X86.Counts.span, X86.Counts.distance]
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m (E.sp + 656#64) b)
      (E.sp + 664#64) (word n + b)) (E.sp + 648#64) b := ⟨_, rfl⟩
  have built : Changes (spots E.sp [(648#64, 24)]) m heap := by rw [eq]; dup_spots
  have one : readLE heap (E.sp + 648#64) 8 = b := by rv_norm [eq]
  have two : readLE heap (E.sp + 664#64) 8 = b + word n := by
    rv_norm [eq]
    exact BitVec.add_comm _ _
  have three : readLE heap (E.vec + 8#64) 8 = readLE m (E.vec + 8#64) 8 := by
    rv_norm [eq, StackReads.foreign w8]
  have four : readLE heap (E.vec + 16#64) 8 = readLE m (E.vec + 16#64) 8 := by
    rv_norm [eq, StackReads.foreign w16]
  rw [← eq] at linked ⊢
  by_cases few : n ≤ 1
  · have small := decide_eq_false (show ¬1 < n by omega)
    rv_norm [small]
    rv_steps 1 linked ex room [r2]
    have now := whole.changes built wide
    refine enterPiece .late 0 now (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl
    · have same : (word 0 == 1#64) = false := by decide
      rv_steps 3 code exT room [r2, r9, block, same, three, four] 18
      refine ⟨_, .refl, heap, built, one, by simpa [word] using two, ?_⟩
      exact ⟨⟨by dsimp only [dupTest]; decide, hold.keep (by simp [evalKept, put_apply]), rfl,
        fun _ => rfl, rfl, rfl⟩, rfl⟩
    · have same : (word 1 == 1#64) = true := by decide
      have fromA := from_ (by decide)
      have intoB := into (by decide)
      rv_steps 1 code exT room [r2, r9, block, same, three, four] 18
      refine enterPiece .tail 1010 now (by decide) fun codeT exT => ?_
      simp only [Piece.image] at codeT exT
      rv_steps 2 codeT exT room [r2, r9, block]
      refine enterPiece .dup 126 (now.changes storeLE_changes
        (List.forall_mem_singleton.mpr intoB.2)) (by decide) fun codeD exD => ?_
      simp only [Piece.image] at codeD exD
      rv_steps 1 codeD exD room [r2, r9, block] 132
      exact ⟨_, .refl, heap, built, one, two, ⟨by dsimp only [dupTest]; decide,
        hold.keep (by simp [evalKept, put_apply]), rfl, nofun, rfl, rfl⟩, rfl⟩
  · have big := decide_eq_true (show 1 < n by omega)
    rv_norm [big]
    rv_steps 1 linked ex room [r2]
    refine ⟨_, .refl, heap, built, one, two, ?_⟩
    simp only [show ¬n = 0 by omega, show ¬n = 1 by omega, ↓reduceIte]
    exact ⟨hold.keep (by simp [evalKept, put_apply]), rfl, trivial,
      by dsimp only [HeapService.base]; decide, rfl, block, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
