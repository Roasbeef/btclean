import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_DROP on x86-64

  The handler moves the end of the stack back by one header and releases the
  block of the element. The second half of OP_2DROP is the same code.

  Checked claims:
  * An empty stack gives the status 17.
  * The machine steps of the removal, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 5578 67
private def dropRaw := isa_region coreAMD64EvalScript 3929 86

private def enterCode := enterRaw.val
private def dropCode := dropRaw.val

private def enterPart : Slice := ⟨5578, enterCode, _, by decide +kernel, enterRaw.property⟩
private def dropPart : Slice := ⟨3929, dropCode, _, by decide +kernel, dropRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head a : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- OP_DROP fails on an empty stack. -/
theorem dropNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 5578, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [top, frame, vecAt, first, last, errAt, alt, altEnd, null,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- OP_DROP finds the top element. -/
theorem dropEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 5578, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3929 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → t.regs i = r i) ∧
      t.regs 1 = out ∧ t.regs 2 = head + 24#64 ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, some, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 n1 n2 => by simp [put_apply, n0, n1, n2], rfl, rfl, rfl⟩

/-- The end of the stack moves back by one header. A nonempty element has a
block to release. -/
theorem dropLast {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (writeVec : UserSpan p.writable vec 24) (ended : r 2 = head + 24#64) (start : r 1 = out)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 3929, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 3972 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 0 = head ∧ t.regs 1 = out) ∧ t.mem = heap
      else Calling sp fs (put r 3 vec) heap (HeapService.delete).base (evalEntry + 3965) t ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  refine enterSlice dropPart dropCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, vecAt, ended, begin_] 43
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, start⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Both ends of the stack are read again after the release. -/
theorem dropRemoved (linked : Linked p m) (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 3965, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3972 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 1 → t.regs i = r i) ∧
      t.regs 0 = head ∧ t.regs 1 = out ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  refine enterSlice dropPart dropCode 36 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex linked [at_, first, last] 43
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 n1 => by simp [put_apply, n0, n1], rfl, rfl, rfl⟩

/-- The elements that are left are counted. -/
theorem dropCounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (from_ : r 1 = out) (ended : r 0 = out + word (24 * count))
    (small : count ≤ 8000512) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 3972, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have headers := headerCount (out := out) small
  refine enterSlice dropPart dropCode 43 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, from_, ended, alt, altEnd, headers]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
