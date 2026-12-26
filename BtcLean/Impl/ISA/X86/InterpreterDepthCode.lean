import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterNumberPush
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_DEPTH and OP_SIZE on x86-64

  Checked claims:
  * OP_DEPTH passes the number of the elements to the first call.
  * OP_SIZE passes the length of the top element. An empty stack gives the
    status 17.
  * The rest of the code is the common push of a number.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def depthRaw := isa_region coreAMD64EvalScript 5648 94
private def sizeRaw := isa_region coreAMD64EvalScript 5742 116
private def missingRaw := isa_region coreAMD64EvalScript 10904 44

private def depthCode := depthRaw.val
private def sizeCode := sizeRaw.val
private def missingCode := missingRaw.val

private def depthPart : Slice := ⟨5648, depthCode, _, by decide +kernel, depthRaw.property⟩
private def sizePart : Slice := ⟨5742, sizeCode, _, by decide +kernel, sizeRaw.property⟩
private def missingPart : Slice := ⟨10904, missingCode, _, by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {fs vec out head a err altHi altLo sp : Word}
  {E : EvalCall} {r g : Nat → Word} {f : Flags} {count len : Nat}

/-- The push of OP_DEPTH after the first call. -/
theorem depthPush (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (slot : g 3 = E.sp + 704#64) (at_ : g 14 = E.vec) (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 704#64 g (evalEntry + 5695) (evalEntry + 5706) (evalEntry + 638) := by
  intro w site linked _
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans frame
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  have r14 := regs.2.2.2.2.1.trans at_
  refine enterSlice depthPart depthCode 47 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, r3, r14]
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
  refine enterSlice depthPart depthCode 58 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- OP_DEPTH up to the first call. -/
theorem depthEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 E.sp)
    (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64) (script : r 12 = E.script)
    (vecAt : readLE m (E.sp + 160#64) 8 = E.vec) (read : UserSpan p.readable E.vec 24)
    (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512) :
    CheckedArrives p ⟨evalEntry + 5648, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 5695) t ∧
      t.regs 7 = E.sp + 704#64 ∧ t.regs 6 = word count ∧
      PushCode p fs E 704#64 g (evalEntry + 5695) (evalEntry + 5706) (evalEntry + 638)) := by
  have r8 : UserSpan p.readable (E.vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable E.vec 8 := by simpa using read.field 0 8 (by decide)
  have headers := headerCount (out := out) small
  refine enterSlice depthPart depthCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, first, last, headers]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, depthPush frame script rfl rfl room⟩

/-- The push of OP_SIZE after the first call. -/
theorem sizePush (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (slot : g 3 = E.sp + 864#64) (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 864#64 g (evalEntry + 5807) (evalEntry + 5822) (evalEntry + 638) := by
  intro w site linked vecAt
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans frame
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  refine enterSlice sizePart sizeCode 65 linked rfl (by decide) fun code ex => ?_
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
  refine enterSlice sizePart sizeCode 80 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- OP_SIZE up to the first call. -/
theorem sizeEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 E.sp)
    (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64) (script : r 12 = E.script)
    (vecAt : readLE m (E.sp + 160#64) 8 = E.vec) (read : UserSpan p.readable E.vec 24)
    (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = out + word (24 * (count + 1))) (small : count ≤ 8000511)
    (at_ : head = out + word (24 * count)) (source : UserSpan p.readable head 24)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word len) :
    CheckedArrives p ⟨evalEntry + 5742, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 5807) t ∧
      t.regs 7 = E.sp + 864#64 ∧ t.regs 6 = word len ∧
      PushCode p fs E 864#64 g (evalEntry + 5807) (evalEntry + 5822) (evalEntry + 638)) := by
  have r8 : UserSpan p.readable (E.vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable E.vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have some := Counts.differ out (n := 24 * (count + 1)) (by omega) (by omega)
  have none := Counts.same (n := 24 * (count + 1)) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  refine enterSlice sizePart sizeCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, vecAt, first, last, some, none, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  have place : out + (word (24 * (count + 1)) + 18446744073709551592#64) = head := by
    rw [at_, show 24 * (count + 1) = 24 * count + 24 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have place8 : out + (word (24 * (count + 1)) + 18446744073709551600#64) = head + 8#64 := by
    rw [← place]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  x86_steps 1 code ex room [top, frame, place, place8, begin_, end_, Counts.span, Counts.distance]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, sizePush frame script rfl room⟩

/-- OP_SIZE fails on an empty stack. -/
theorem sizeNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 5742, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice sizePart sizeCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
  refine enterSlice missingPart missingCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
