import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.InterpreterUnaryCode

/-!
  # The operand of OP_PICK and OP_ROLL on x86-64

  Both opcodes share one handler. It reads the top element as a number and
  removes it. A number below zero and a number that is not less than the
  count of the other elements lead to the exit for a missing operand.

  Checked claims:
  * The machine steps before and after the call that reads the number.
  * The 32-bit register has the number. Both tests of it agree with the
    reference.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 3098 230
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨3098, enterCode, _, by decide +kernel, enterRaw.property⟩

private def findRaw := isa_region coreAMD64EvalScript 12939 20
private def findCode := findRaw.val
private def findPart : Slice := ⟨12939, findCode, _, by decide +kernel, findRaw.property⟩

private def fewRaw := isa_region coreAMD64EvalScript 10023 44
private def fewCode := fewRaw.val
private def fewPart : Slice := ⟨10023, fewCode, _, by decide +kernel, fewRaw.property⟩

private def rangeRaw := isa_region coreAMD64EvalScript 11261 49
private def rangeCode := rangeRaw.val
private def rangePart : Slice := ⟨11261, rangeCode, _, by decide +kernel, rangeRaw.property⟩

/-- OP_PICK and OP_ROLL find fewer than two elements. -/
theorem pickFew : FewCode 3098 10023 1 := by
  few_code 1 enterPart enterCode 0

/-- The exit for fewer than two elements. -/
theorem pickExit : ShortExit 10023 := by
  intro p m fs sp err altHi altLo r f linked room top frame ends
  obtain ⟨errAt, some, write, alt, altEnd⟩ := ends
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice fewPart fewCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The exit for a number that is out of range. -/
theorem pickRangeExit : ShortExit 11261 := by
  intro p m fs sp err altHi altLo r f linked room top frame ends
  obtain ⟨errAt, some, write, alt, altEnd⟩ := ends
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice rangePart rangeCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

variable {p : Permissions} {m : Memory} {fs sp vec out head a : Word} {r : Nat → Word} {f : Flags}
  {count cap n i : Nat} {v : Int}

/-- With two elements the top one is read as a number. -/
theorem pickEnter (b : Body p m sp vec out (count + 2) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + 3098, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs r heap coreAMD64ReadNumberBase (evalEntry + 3161) t ∧
      t.regs 7 = sp + 208#64 ∧ t.regs 6 = out + word (24 * (count + 1)) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 2) (k := 1) (by omega) (by decide)
  have place : out + (word (24 * (count + 2)) + 18446744073709551592#64) =
      out + word (24 * (count + 1)) := by
    rw [show 24 * (count + 2) = 24 * (count + 1) + 24 by omega, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    minimal, show ¬count + 2 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, storeLE 8 m (sp + 56#64) (out + word (24 * (count + 2))),
    by spot_changes, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, rfl, place, rfl, rfl⟩

/-- The number in a 32-bit register. -/
def pickIndex (v : Int) : Word :=
  BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofInt 64 v))

/-- The number is moved to a register and the operand is removed. -/
theorem pickPop {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c)
    (value : readLE m (sp + 208#64) 8 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31) :
    Removal p sp fs vec out head a c (fun t => t.pc = evalEntry + 3251 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧ t.regs 3 = pickIndex v)
      ⟨evalEntry + 3161, r, f, m, fs⟩ := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  obtain ⟨some, -, -⟩ := end_differs at_ few
  have signed : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have high : decide ((2147483647#64).toInt < (BitVec.ofInt 64 v).toInt) = false := by
    rw [signed]
    exact decide_eq_false (by
      rw [show (2147483647#64).toInt = 2147483647 by decide]
      omega)
  have low : decide ((18446744071562067968#64).toInt ≤ (BitVec.ofInt 64 v).toInt) = true := by
    rw [signed]
    exact decide_eq_true (by
      rw [show (18446744071562067968#64).toInt = -2147483648 by decide]
      omega)
  refine enterSlice enterPart enterCode 63 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [top, frame, vecAt, first, last, some, begin_, value, high, low,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨_, evalEntry + 3251, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, by decide, rfl, rfl,
      ?_⟩
    intro v site _ _ _ _
    have regs := calleeSaved_all.mp site.kept
    exact ⟨site.pc ▸ by decide, v, .refl, ⟨site.pc, site.tls, site.top, regs.2.1.trans frame,
      regs.2.2.1, regs.1⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
