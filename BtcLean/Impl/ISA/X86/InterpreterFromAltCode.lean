import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_FROMALTSTACK on x86-64

  The handler copies the top element of the alternative stack to the main
  stack, by the growing insertion if the main stack is full. Then it removes
  the element from the alternative stack.

  Checked claims:
  * An empty alternative stack gives the status 18.
  * The machine steps around the insertion and around the removal.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 4480 275
private def growRaw := isa_region coreAMD64EvalScript 8484 37
private def emptyRaw := isa_region coreAMD64EvalScript 10785 26

private def mainCode := mainRaw.val
private def growCode := growRaw.val
private def noneCode := emptyRaw.val

private def mainPart : Slice := ⟨4480, mainCode, _, by decide +kernel, mainRaw.property⟩
private def growPart : Slice := ⟨8484, growCode, _, by decide +kernel, growRaw.property⟩
private def nonePart : Slice := ⟨10785, noneCode, _, by decide +kernel, emptyRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altLo vec out head place a : Word}
  {r : Nat → Word} {f : Flags} {count n : Nat}

/-- OP_FROMALTSTACK fails on an empty alternative stack. It enters the common
exit behind the loop over the elements. -/
theorem fromAltNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altLo) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 4480, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1388 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 15 = altLo ∧ t.regs 14 = 0 ∧ t.mem = storeLE 4 m err 18) := by
  have whole := linked
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, alt, altEnd, beq_self_eq_true, ↓reduceIte]
  refine enterSlice nonePart noneCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl⟩

/-- The registers that the handler has changed when it knows both places. -/
def fromAltRegs : List Nat := [0, 1, 3, 13, 15]

/-- The handler finds the top element of the alternative stack and the end of
the main stack. -/
theorem fromAltEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = head + 24#64) (at_ : head = altLo + word (24 * count))
    (small : count ≤ 8000511) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (last : readLE m (vec + 8#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 4480, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4534 ∧ t.fsBase = fs ∧ (∀ j ∉ fromAltRegs, t.regs j = r j) ∧
      t.regs 0 = vec ∧ t.regs 1 = head + 24#64 ∧ t.regs 3 = place ∧ t.regs 13 = head ∧
      t.regs 15 = altLo ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have some' : (altLo == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, alt, altEnd, vecAt, last, some', other, end_cancels,
    Bool.false_eq_true, ↓reduceIte] 54
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
    simp only [fromAltRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [put_apply, other], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Without room the insertion is called. -/
theorem fromAltFull (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r0 : r 0 = vec) (at_ : r 3 = place)
    (from_ : r 13 = head) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (full : readLE m (vec + 16#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 4534, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m growEntry (evalEntry + 8502) t ∧ t.regs 7 = vec ∧ t.regs 6 = place ∧
      t.regs 2 = head) := by
  have whole := linked
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  refine enterSlice mainPart mainCode 54 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [r0, at_, full, beq_self_eq_true, ↓reduceIte]
  refine enterSlice growPart growCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, at_, from_, vecAt]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- After the insertion both ends of the alternative stack are read again. -/
theorem fromAltGrown (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = a) :
    CheckedArrives p ⟨evalEntry + 8502, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4691 ∧ t.fsBase = fs ∧ t.regs = put (put r 1 a) 15 altLo ∧
      t.mem = m) := by
  refine enterSlice growPart growCode 18 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, alt, altEnd]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The end of the alternative stack moves back. The block of the removed
element is released if there is one. -/
theorem fromAltPop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (altEnd : r 1 = head + 24#64)
    (alt : r 15 = altLo) (at_ : head = altLo + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24)
    (away : Apart (sp - BitVec.ofNat 64 65760, 67616) (head, 24))
    (begin_ : readLE m head 8 = a) (stop : readLE m (head + 16#64) 8 = a + word n) :
    CheckedArrives p ⟨evalEntry + 4691, r, f, m, fs⟩ (fun t =>
      if a = 0 then t.pc = evalEntry + 652 ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 7 → j ≠ 13 → t.regs j = r j) ∧ t.regs 13 = head ∧
        t.mem = storeLE 8 m (sp + 328#64) head
      else Calling sp fs (put r 13 head) (storeLE 8 m (sp + 328#64) head)
        (HeapService.delete).base (evalEntry + 4736) t ∧ t.regs 7 = a ∧ t.regs 6 = word n) := by
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  refine enterSlice mainPart mainCode 211 linked rfl (by decide) fun code ex => ?_
  by_cases null : a = 0#64
  · subst null
    x86_steps 3 code ex room [top, frame, altEnd, alt, some, begin_, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n7 n13 => by
      simp [put_apply, n7, n13], rfl, rfl⟩
  · have test : (a == 0#64) = false := by simpa using null
    have field : (16#64 : Word).toNat + 8 ≤ 24 := by decide
    have far := (away.mono_right (Part.at_ (s := (head, 24)) 16#64 8 field)).reads
    x86_steps 4 code ex room [top, frame, altEnd, alt, some, begin_, test, Bool.false_eq_true,
      ↓reduceIte, StackReads.foreign far, stop, Counts.distance]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- After the release both ends of the alternative stack are read again. -/
theorem fromAltFreed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 4736, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 652 ∧ t.fsBase = fs ∧ t.regs = put (put r 13 head) 15 altLo ∧
      t.mem = m) := by
  refine enterSlice mainPart mainCode 256 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, alt, altEnd]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
