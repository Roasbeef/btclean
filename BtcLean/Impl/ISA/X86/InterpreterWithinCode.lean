import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_WITHIN on x86-64

  Checked claims:
  * A stack with fewer than three elements gives the status 17.
  * Otherwise the three operands are read as numbers, from the lowest to the
    top element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 6197 75
private def readRaw := isa_region coreAMD64EvalScript 14183 178
private def missingRaw := isa_region coreAMD64EvalScript 11085 44

private def enterCode := enterRaw.val
private def readCode := readRaw.val
private def missingCode := missingRaw.val

private def enterPart : Slice := ⟨6197, enterCode, _, by decide +kernel, enterRaw.property⟩
private def readPart : Slice := ⟨14183, readCode, _, by decide +kernel, readRaw.property⟩
private def missingPart : Slice := ⟨11085, missingCode, _, by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- The unsigned test of the size of a short stack. -/
private theorem short_bytes (few : count ≤ 2) :
    (decide ((word (24 * count)).toNat < (48#64).toNat) || word (24 * count) == 48#64) = true := by
  interval_cases count <;> decide

/-- The number of the elements minus two or three does not wrap. -/
private theorem enough {j : Nat} (small : count ≤ 8000509) (pos : 0 < j) (few : j ≤ 3) :
    decide ((word (count + 3) + BitVec.ofNat 64 (2 ^ 64 - j)).toNat <
      (word (count + 3)).toNat) = true := by
  rw [decide_eq_true_iff, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The place of an operand relative to the end of the stack. -/
private theorem operand_place {i j : Nat} {c : Word} (whole : word (24 * j) + c = 0#64) :
    out + (word (24 * (i + j)) + c) = out + word (24 * i) := by
  rw [Nat.mul_add, ← Counts.add, BitVec.add_assoc, whole, BitVec.add_zero]

/-- OP_WITHIN fails on a short stack. -/
theorem withinShort (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 2) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 6197, r, f, m, fs⟩ (fun t => ∃ heap,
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

/-- Otherwise it first reads the value. -/
theorem withinEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000509)
    (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + 6197, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 14207) t ∧
      t.regs 7 = sp + 240#64 ∧ t.regs 6 = out + word (24 * count) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 3 = 0 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have size : (word (24 * (count + 3))).toNat = 24 * (count + 3) := Counts.value (by omega)
  have test : (decide ((word (24 * (count + 3))).toNat < (48#64).toNat) ||
      word (24 * (count + 3)) == 48#64) = false := by
    rw [size, Bool.or_eq_false_iff]
    refine ⟨decide_eq_false (by simp; omega), beq_false_of_ne fun same => ?_⟩
    have := congrArg BitVec.toNat same
    rw [size] at this
    simp at this
    omega
  have number : (word (24 * (count + 3))).sshiftRight 3 * 12297829382473034411#64 =
      word (count + 3) := by simpa using headerCount (out := 0) (count := count + 3) (by omega)
  have more := enough (j := 3) small (by decide) (by decide)
  simp only [show BitVec.ofNat 64 (2 ^ 64 - 3) = 18446744073709551613#64 from rfl] at more
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    number, minimal, more, Bool.false_eq_true, ↓reduceIte]
  have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * (count + 3)))) := by spot_changes
  have now := linked.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  refine enterSlice readPart readCode 0 now rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame]
  exact ⟨by dsimp only; decide, _, .refl, _, _, built, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl,
    operand_place (by decide), rfl, rfl, rfl, frame, rfl⟩

/-- Then it reads the lower bound. -/
theorem withinSecond (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (minimal : r 3 = 0)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000509) :
    CheckedArrives p ⟨evalEntry + 14207, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 14307) t ∧
      t.regs 7 = sp + 248#64 ∧ t.regs 6 = out + word (24 * (count + 1)) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 3 = 0 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have number : (word (24 * (count + 3))).sshiftRight 3 * 12297829382473034411#64 =
      word (count + 3) := by simpa using headerCount (out := 0) (count := count + 3) (by omega)
  have more := enough (j := 2) small (by decide) (by decide)
  simp only [show BitVec.ofNat 64 (2 ^ 64 - 2) = 18446744073709551614#64 from rfl] at more
  refine enterSlice readPart readCode 24 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, minimal, vecAt, first, last, Counts.span,
    Counts.distance, number, more, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl,
    storeLE 8 m (sp + 56#64) (out + word (24 * (count + 3))), _, by spot_changes,
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      fun _ _ => rfl⟩, rfl, operand_place (i := count + 1) (j := 2) (by decide), rfl, rfl,
    minimal, frame, rfl⟩

/-- Last it reads the upper bound. -/
theorem withinThird (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (minimal : r 3 = 0)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000509) :
    CheckedArrives p ⟨evalEntry + 14307, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 14361) t ∧
      t.regs 7 = sp + 256#64 ∧ t.regs 6 = out + word (24 * (count + 2)) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have some := Counts.differ out (n := 24 * (count + 3)) (by omega) (by omega)
  have none := Counts.same (n := 24 * (count + 3)) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  refine enterSlice readPart readCode 124 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, minimal, vecAt, first, last, some, none, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl,
    storeLE 8 m (sp + 56#64) (out + word (24 * (count + 3))), _, by spot_changes,
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      fun _ _ => rfl⟩, rfl, operand_place (i := count + 2) (j := 1) (by decide), rfl, rfl,
    frame, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
