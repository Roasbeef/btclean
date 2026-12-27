import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterNumberPush
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of the unary arithmetic opcodes on x86-64

  The operation itself is in `InterpreterUnaryTable`.

  Checked claims:
  * An empty stack gives the status 17. Otherwise the top element is read as
    a number.
  * After the operation the handler removes the operand and pushes the
    result.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 2456 108
private def mainRaw := isa_region coreAMD64EvalScript 7572 129
private def missingRaw := isa_region coreAMD64EvalScript 11398 44

private def enterCode := enterRaw.val
private def mainCode := mainRaw.val
private def missingCode := missingRaw.val

private def enterPart : Slice := ⟨2456, enterCode, _, by decide +kernel, enterRaw.property⟩
private def mainPart : Slice := ⟨7572, mainCode, _, by decide +kernel, mainRaw.property⟩
private def missingPart : Slice := ⟨11398, missingCode, _, by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head a : Word}
  {E : EvalCall} {r g : Nat → Word} {f : Flags} {count : Nat}

/-- The unary opcodes fail on an empty stack. -/
theorem unaryNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 2456, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
  refine enterSlice missingPart missingCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Otherwise they read the top element as a number. -/
theorem unaryEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 1))) (small : count ≤ 8000511)
    (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + 2456, r, f, m, fs⟩ (fun t => ∃ g,
      Calling sp fs g m coreAMD64ReadNumberBase (evalEntry + 2527) t ∧
      t.regs 7 = sp + 216#64 ∧ t.regs 6 = out + word (24 * count) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have some := Counts.differ out (n := 24 * (count + 1)) (by omega) (by omega)
  have none := Counts.same (n := 24 * (count + 1)) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, some, none, minimal, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  have place : out + (word (24 * (count + 1)) + 18446744073709551592#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 1) = 24 * count + 24 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, place, rfl, rfl, frame, rfl⟩

/-- The operand is removed. -/
theorem unaryPop {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => t.pc = evalEntry + 7628 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12)
      ⟨evalEntry + 7572, r, f, m, fs⟩ := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  obtain ⟨some, -, -⟩ := end_differs at_ small
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 7628, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site _ _ _ _
    have regs := calleeSaved_all.mp site.kept
    exact ⟨site.pc ▸ by decide, v, .refl, ⟨site.pc, site.tls, site.top, regs.2.1.trans frame,
      regs.2.2.1⟩, rfl⟩

/-- The push of the result after the first call. -/
theorem unaryPush (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (slot : g 3 = E.sp + 896#64) (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 896#64 g (evalEntry + 7650) (evalEntry + 7665) (evalEntry + 638) := by
  intro w site linked vecAt
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans frame
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  refine enterSlice mainPart mainCode 78 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, r3, vecAt]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro x site linked _ null
  obtain ⟨pcW, r', f, m, fsW⟩ := x
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans r5
  have r12 := regs.2.2.1.trans r12
  refine enterSlice mainPart mainCode 93 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- The result goes to the first call. -/
theorem unaryStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 E.sp)
    (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64) (script : r 12 = E.script)
    (value : readLE m (E.sp + 216#64) 8 = a) :
    CheckedArrives p ⟨evalEntry + 7628, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 7650) t ∧
      t.regs 7 = E.sp + 896#64 ∧ t.regs 6 = a ∧
      PushCode p fs E 896#64 g (evalEntry + 7650) (evalEntry + 7665) (evalEntry + 638)) := by
  refine enterSlice mainPart mainCode 56 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, value]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, unaryPush frame script rfl room⟩

end BtcLean.Impl.ISA.X86.Interpreter
