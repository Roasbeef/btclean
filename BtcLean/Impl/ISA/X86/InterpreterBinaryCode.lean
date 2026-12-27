import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterNumberPush
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of the binary arithmetic opcodes on x86-64

  The operation itself is in `InterpreterBinaryTable`.

  Checked claims:
  * A stack with fewer than two elements gives the status 17.
  * Otherwise both elements are read as numbers.
  * After the operation the handler removes both operands, pushes the result
    and counts the elements again.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 2304 75
private def bodyRaw := isa_region coreAMD64EvalScript 11914 386
private def missingRaw := isa_region coreAMD64EvalScript 11217 44

private def enterCode := enterRaw.val
private def bodyCode := bodyRaw.val
private def missingCode := missingRaw.val

private def enterPart : Slice := ⟨2304, enterCode, _, by decide +kernel, enterRaw.property⟩
private def bodyPart : Slice := ⟨11914, bodyCode, _, by decide +kernel, bodyRaw.property⟩
private def missingPart : Slice := ⟨11217, missingCode, _, by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head a x : Word}
  {E : EvalCall} {r g : Nat → Word} {f : Flags} {count : Nat}

/-- The unsigned test of the size of a short stack. -/
private theorem short_bytes (few : count ≤ 1) :
    (decide ((word (24 * count)).toNat < (24#64).toNat) || word (24 * count) == 24#64) = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl <;> decide

/-- The binary opcodes fail on a short stack. -/
theorem binaryShort (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 1) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 2304, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      FailedAt fs sp (r 12) altHi altLo (storeLE 4 heap err 17) t) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have test := short_bytes few
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    ↓reduceIte]
  have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * count))) := by spot_changes
  have now := linked.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  refine enterSlice missingPart missingCode 0 now rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, top, frame, rfl,
    rfl, rfl, rfl, rfl⟩

/-- Otherwise they first read the lower operand. -/
theorem binaryEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 2))) (small : count ≤ 8000510)
    (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + 2304, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 11938) t ∧
      t.regs 7 = sp + 224#64 ∧ t.regs 6 = out + word (24 * count) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 3 = 0 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have size : (word (24 * (count + 2))).toNat = 24 * (count + 2) := Counts.value (by omega)
  have test : (decide ((word (24 * (count + 2))).toNat < (24#64).toNat) ||
      word (24 * (count + 2)) == 24#64) = false := by
    rw [size, Bool.or_eq_false_iff]
    refine ⟨decide_eq_false (by simp), beq_false_of_ne fun same => ?_⟩
    have := congrArg BitVec.toNat same
    rw [size] at this
    simp at this
  have headers := headerCount (out := 0) (count := count + 2) (by omega)
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    Bool.false_eq_true, ↓reduceIte]
  have number : (word (24 * (count + 2))).sshiftRight 3 * 12297829382473034411#64 =
      word (count + 2) := by simpa using headers
  have more : decide ((word (count + 2) + 18446744073709551614#64).toNat <
      (word (count + 2)).toNat) = true := by
    rw [decide_eq_true_iff, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  x86_steps 1 code ex room [top, frame, number, minimal, more, ↓reduceIte]
  have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * (count + 2)))) := by spot_changes
  have now := linked.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  have place : out + (word (24 * (count + 2)) + 18446744073709551568#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 2) = 24 * count + 48 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  refine enterSlice bodyPart bodyCode 0 now rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame]
  exact ⟨by dsimp only; decide, _, .refl, _, _, built, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, place, rfl, rfl,
    rfl, frame, rfl⟩

/-- Then they read the top element. -/
theorem binaryNext (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (minimal : r 3 = 0)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 1))) (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 11938, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 11992) t ∧
      t.regs 7 = sp + 232#64 ∧ t.regs 6 = out + word (24 * count) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have some := Counts.differ out (n := 24 * (count + 1)) (by omega) (by omega)
  have none := Counts.same (n := 24 * (count + 1)) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  refine enterSlice bodyPart bodyCode 24 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, minimal, vecAt, first, last, some, none, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  have place : out + (word (24 * (count + 1)) + 18446744073709551592#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 1) = 24 * count + 24 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  exact ⟨by dsimp only; decide, _, .refl,
    storeLE 8 m (sp + 56#64) (out + word (24 * (count + 1))), _, by spot_changes,
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      fun _ _ => rfl⟩, rfl, place, rfl, rfl, frame, rfl⟩

/-- The upper operand is removed. The code then reads the ends of the stack
again. -/
theorem binaryPop {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => (t.pc = evalEntry + 12116 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 13 = r 13 ∧
      t.regs 0 = head ∧ t.regs 1 = out) ⟨evalEntry + 12050, r, f, m, fs⟩ := by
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
  refine enterSlice bodyPart bodyCode 136 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 12109, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site linked _ firstV lastV
    have regs := calleeSaved_all.mp site.kept
    obtain ⟨pcV, q, f, m, fsV⟩ := v
    obtain ⟨pc, topV, -, tls, df⟩ := site
    dsimp only at *
    subst pc tls
    have r3 : q 3 = vec := regs.1
    refine enterSlice bodyPart bodyCode 195 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex linked [r3, firstV, lastV] 202
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, rfl, topV,
      regs.2.1.trans frame, regs.2.2.1⟩, regs.2.2.2.1, rfl, rfl⟩, rfl⟩

/-- The lower operand is removed. -/
theorem binaryPopLower {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (write : UserSpan p.writable vec 24)
    (start : r 1 = out) (ended : r 0 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => (t.pc = evalEntry + 12161 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 13 = r 13)
      ⟨evalEntry + 12116, r, f, m, fs⟩ := by
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  obtain ⟨some, -, -⟩ := end_differs at_ small
  rw [Bool.beq_comm] at some
  refine enterSlice bodyPart bodyCode 202 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, start, ended, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 12161, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site _ _ _ _
    have regs := calleeSaved_all.mp site.kept
    exact ⟨site.pc ▸ by decide, v, .refl, ⟨⟨site.pc, site.tls, site.top, regs.2.1.trans frame,
      regs.2.2.1⟩, regs.2.2.2.1⟩, rfl⟩

/-- The push of the result after the first call. -/
theorem binaryPush (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (slot : g 3 = E.sp + 928#64) (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 928#64 g (evalEntry + 12179) (evalEntry + 12194) (evalEntry + 12221) := by
  intro w site linked vecAt
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans frame
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  refine enterSlice bodyPart bodyCode 265 linked rfl (by decide) fun code ex => ?_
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
  refine enterSlice bodyPart bodyCode 280 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- The result goes to the first call. -/
theorem binaryStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 E.sp)
    (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64) (script : r 12 = E.script) :
    CheckedArrives p ⟨evalEntry + 12161, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 12179) t ∧
      t.regs 7 = E.sp + 928#64 ∧ t.regs 6 = r 13 ∧
      PushCode p fs E 928#64 g (evalEntry + 12179) (evalEntry + 12194) (evalEntry + 12221)) := by
  refine enterSlice bodyPart bodyCode 247 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, binaryPush frame script rfl room⟩

end BtcLean.Impl.ISA.X86.Interpreter
