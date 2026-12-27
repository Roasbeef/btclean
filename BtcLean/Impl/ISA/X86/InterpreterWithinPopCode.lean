import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterSlice
import BtcLean.Impl.ISA.X86.InterpreterUnaryTable

/-!
  # The comparison and the removals of OP_WITHIN on x86-64

  Checked claims:
  * `withinCompare`: the low byte of R13 says whether the value lies in the
    range of the reference.
  * The three operands are removed. At the end RBX holds the first free place
    of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 14361 204

private def mainCode := mainRaw.val

private def mainPart : Slice := ⟨14361, mainCode, _, by decide +kernel, mainRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out head a : Word} {r : Nat → Word}
  {f : Flags} {count : Nat} {x low high : Int}

/-- The low byte after a comparison. -/
private theorem setByte (b : Bool) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
    0#64) &&& ~~~255#64 ||| if b = true then 1#64 else 0#64) = if b then 1#8 else 0#8 := by
  cases b <;> decide

/-- The value is compared with both bounds. -/
theorem withinCompare (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (value : readLE m (sp + 240#64) 8 = BitVec.ofInt 64 x)
    (lower : readLE m (sp + 248#64) 8 = BitVec.ofInt 64 low)
    (upper : readLE m (sp + 256#64) 8 = BitVec.ofInt 64 high) (small : x.natAbs < 2 ^ 31)
    (smallL : low.natAbs < 2 ^ 31) (smallH : high.natAbs < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 14361, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 14391 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧
      (t.regs 13).truncate 8 = (if decide (low ≤ x ∧ x < high) then 1#8 else 0#8) ∧
      t.mem = m) := by
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, value, lower, upper] 30
  rw [operand_toInt (v := x) (by omega), operand_toInt (v := low) (by omega)]
  by_cases below : x < low
  · rw [decide_eq_true below, ite_eq_left rfl, decide_eq_false (by omega)]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl⟩
  · rw [decide_eq_false below, ite_eq_right Bool.false_ne_true]
    x86_steps 1 code ex room [top, frame, upper] 30
    rw [operand_toInt (v := x) (by omega), operand_toInt (v := high) (by omega)]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, ?_, rfl⟩
    rw [show decide (low ≤ x ∧ x < high) = decide (x < high) by
      rw [decide_eq_decide]; omega]
    exact setByte _

/-- The upper bound is removed. The code then reads the ends of the stack again. -/
theorem withinPopHigh {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => (t.pc = evalEntry + 14457 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 13 = r 13 ∧
      t.regs 2 = head ∧ t.regs 1 = out) ⟨evalEntry + 14391, r, f, m, fs⟩ := by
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
  refine enterSlice mainPart mainCode 30 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, some, begin_,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, first, last, gap.read_store, stop_, Counts.span,
      Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 14450, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site linked _ firstV lastV
    have regs := calleeSaved_all.mp site.kept
    obtain ⟨pcV, q, f, m, fsV⟩ := v
    obtain ⟨pc, topV, -, tls, df⟩ := site
    dsimp only at *
    subst pc tls
    have r3 : q 3 = vec := regs.1
    refine enterSlice mainPart mainCode 89 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex linked [r3, firstV, lastV] 96
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, rfl, topV,
      regs.2.1.trans frame, regs.2.2.1⟩, regs.2.2.2.1, rfl, rfl⟩, rfl⟩

/-- The lower bound is removed. -/
theorem withinPopLow {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24) (start : r 1 = out) (ended : r 2 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => (t.pc = evalEntry + 14509 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 13 = r 13 ∧
      t.regs 0 = head ∧ t.regs 1 = out) ⟨evalEntry + 14457, r, f, m, fs⟩ := by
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
  refine enterSlice mainPart mainCode 96 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, start, ended, some, begin_,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl, rfl, start⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, start, ended, gap.read_store, stop_, Counts.span,
      Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 14502, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site linked _ firstV lastV
    have regs := calleeSaved_all.mp site.kept
    obtain ⟨pcV, q, f, m, fsV⟩ := v
    obtain ⟨pc, topV, -, tls, df⟩ := site
    dsimp only at *
    subst pc tls
    have r3 : q 3 = vec := regs.1
    refine enterSlice mainPart mainCode 141 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex linked [r3, firstV, lastV] 148
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, rfl, topV,
      regs.2.1.trans frame, regs.2.2.1⟩, regs.2.2.2.1, rfl, rfl⟩, rfl⟩

/-- The value is removed. -/
theorem withinPopValue {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24) (start : r 1 = out) (ended : r 0 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => (t.pc = evalEntry + 14558 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 13 = r 13 ∧
      t.regs 3 = head) ⟨evalEntry + 14509, r, f, m, fs⟩ := by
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
  rw [Bool.beq_comm] at some
  refine enterSlice mainPart mainCode 148 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, start, ended, some, begin_,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, start, ended, gap.read_store, stop_, Counts.span,
      Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 14554, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site linked _ firstV lastV
    have regs := calleeSaved_all.mp site.kept
    obtain ⟨pcV, q, f, m, fsV⟩ := v
    obtain ⟨pc, topV, -, tls, df⟩ := site
    dsimp only at *
    subst pc tls
    have r14 : q 14 = vec := regs.2.2.2.2.1
    refine enterSlice mainPart mainCode 193 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex linked [r14, lastV] 197
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, rfl, topV,
      regs.2.1.trans frame, regs.2.2.1⟩, regs.2.2.2.1, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
