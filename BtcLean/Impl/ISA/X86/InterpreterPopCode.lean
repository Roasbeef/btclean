import BtcLean.Impl.ISA.X86.InterpreterAnswerCode
import BtcLean.Impl.ISA.X86.InterpreterHashCode

/-!
  # The code of popstack on x86-64

  EQUALVERIFY removes a true answer with a call of popstack. That function
  jumps to the sized delete, which then returns to the interpreter.

  Checked claims:
  * The machine steps of the call and of the function.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out a head back guard altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {c count : Nat}

/-- The call. -/
theorem verifyCall (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec) :
    CheckedArrives p ⟨evalEntry + 12710, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 3 vec) m coreAMD64PopStackBase (evalEntry + 12725) t ∧
        t.regs 7 = vec) := by
  have ex := (linked.piece .verify).2
  replace linked := (linked.piece .verify).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 12710 = Piece.verify.base + 0 by decide]
  x86_steps 1 linked ex room [top, frame, vecAt]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The elements that are left are counted. -/
theorem verifyCounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 12725, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have full := linked
  have ex := (linked.piece .verify).2
  replace linked := (linked.piece .verify).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 12725 = Piece.verify.base + 15 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex room [top, frame, at_, alt, altEnd]
  refine enterPiece .loop 169 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [first, last] 194
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
    rfl, ?_, rfl⟩
  have := RV64.Eval.count out (n := count) (by omega)
  refine Eq.trans ?_ this
  change (out + (word (24 * count) + -out)).sshiftRight 3 * _ = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The stack slots of the function. -/
def popSlots : List (Word × Nat) := [(18446744073709551576#64, 32)]

/-- The end of the stack moves back by one header. -/
theorem popBody (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (at_ : r 7 = vec)
    (user : back.toNat < 2 ^ 47) (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (awayHead : Apart (sp - BitVec.ofNat 64 65760, 67616) (head, 24))
    (gapGuard : DisjointRead vec 24 (fs + 40#64) 8)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (from_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨coreAMD64PopStackBase, r, f, m, fs⟩ (fun t =>
      Changes ((vec + 8#64, 8) :: spots sp popSlots) m t.mem ∧ readLE t.mem (vec + 8#64) 8 = head ∧
      t.fsBase = fs ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      if a = 0 then t.pc = back ∧ t.regs 4 = sp
      else t.pc = (HeapService.delete).base ∧ t.regs 4 = sp + 18446744073709551608#64 ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked .pop).2
  replace linked := (linked .pop).1
  simp only [Code.base, Code.image] at linked ex
  rw [show coreAMD64PopStackBase = coreAMD64PopStackBase + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs from_ small
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have v8 := lowVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using lowVec.field 0 8 (by decide)
  have lowHead : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 24 := awayHead.reads
  have h16 := lowHead.field 16 8 (by decide)
  have h0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 head 8 := by
    simpa using lowHead.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have gap0 : DisjointRead (vec + 8#64) 8 head 8 := by
    simpa using ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8
      (by decide)).field 0 8 (by decide)
  have gapG : DisjointRead (vec + 8#64) 8 (fs + 40#64) 8 := gapGuard.storeField 8 8 (by decide)
  have farVec : DisjointRead (vec + 8#64) 8 (sp - BitVec.ofNat 64 65760) 67616 :=
    (show DisjointRead vec 24 (sp - BitVec.ofNat 64 65760) 67616 from
      awayVec.symm.reads).storeField 8 8 (by decide)
  have built : Changes ((vec + 8#64, 8) :: spots sp popSlots) m (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 m (sp + 18446744073709551600#64) (r 5)) (sp + 18446744073709551592#64) (r 3))
      (sp + 18446744073709551576#64) guard) (vec + 8#64) head) := by
    refine Changes.trans (.behind ?_) (.wider storeLE_changes)
    spot_changes
  by_cases none : a = 0#64
  · subst none
    x86_steps 8 linked ex room [top, at_, first, last, some, begin_, guardAt, StackReads.foreign v8,
      StackReads.foreign v0, StackReads.foreign h16, StackReads.foreign h0, link,
      StackReads.foreign awayGuard, gap.read_store, gap0.read_store, gapG.read_store,
      StackReads.beyondTop farVec, beq_self_eq_true, Bool.not_true, BitVec.add_right_neg,
      Bool.false_eq_true, ↓reduceIte]
    have c8 : (18446744073709551568#64 + 24 : Word) = 18446744073709551592#64 := by decide
    have c16 : (18446744073709551568#64 + (24 + 8) : Word) = 18446744073709551600#64 := by decide
    have c24 : (18446744073709551568#64 + (24 + (8 + 8)) : Word) = 18446744073709551608#64 := by
      decide
    have c32 : (18446744073709551568#64 + (24 + (8 + (8 + 8))) : Word) = 0#64 := by decide
    rw [c24]
    refine ⟨?_, built, StackReads.eight _ _ _, ?_, ?_⟩
    · x86_norm [StackReads.beyondTop farVec, link]
      exact user
    · rw [calleeSaved_all]
      simp only [Nat.reduceEqDiff, ↓reduceIte, c8, c16]
      refine ⟨?_, ?_, trivial, trivial, trivial, trivial⟩ <;> x86_norm [StackReads.beyondTop farVec]
    · rw [c32, BitVec.add_zero]
      refine ⟨?_, rfl⟩
      x86_norm [StackReads.beyondTop farVec, link]
  · have some' : (a == 0#64) = false := by simpa using none
    x86_steps 8 linked ex room [top, at_, first, last, some, begin_, guardAt, StackReads.foreign v8,
      StackReads.foreign v0, StackReads.foreign h16, StackReads.foreign h0, stop_, some',
      StackReads.foreign awayGuard, gap.read_store, gap0.read_store, gapG.read_store,
      StackReads.beyondTop farVec, beq_self_eq_true, Bool.not_true, BitVec.add_right_neg,
      Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, built, StackReads.eight _ _ _, rfl, ?_, ?_⟩
    · x86_norm [StackReads.beyondTop farVec]
      simp [calleeSaved, put_apply]
    · rw [ite_eq_right (show ¬a = 0#64 from none)]
      exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
