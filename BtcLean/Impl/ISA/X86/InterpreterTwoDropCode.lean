import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterEqualCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_2DROP on x86-64

  The handler checks for two elements, removes the first one and goes on with
  the code of OP_DROP.

  Checked claims:
  * Fewer than two elements give the status 17.
  * The machine steps of the first removal.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def dropRaw := isa_region coreAMD64EvalScript 3838 91
private def missingRaw := isa_region coreAMD64EvalScript 10593 44

private def dropCode := dropRaw.val
private def missingCode := missingRaw.val

private def dropPart : Slice := ⟨3838, dropCode, _, by decide +kernel, dropRaw.property⟩
private def missingPart : Slice := ⟨10593, missingCode, _, by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head a : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- OP_2DROP needs two elements. -/
theorem twoDropShort (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 1) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 3838, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have test : (decide ((word (24 * count)).toNat < (24#64).toNat) || word (24 * count) == 24#64) =
      true := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl <;> decide
  refine enterSlice dropPart dropCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    ↓reduceIte]
  refine enterSlice missingPart missingCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The end of the stack moves back by one header. A nonempty element has a
block to release. -/
theorem twoDropFirst {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 48#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000510)
    (source : UserSpan p.readable (head + 24#64) 24) (apart : Apart (vec, 24) (head + 24#64, 24))
    (begin_ : readLE m (head + 24#64) 8 = a)
    (stop_ : readLE m (head + 24#64 + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 3838, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head + 24#64 ∧
      if a = 0 then (t.pc = evalEntry + 3929 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 2 = head + 24#64 ∧ t.regs 1 = out) ∧
          t.mem = heap
      else Calling sp fs (put r 3 vec) heap (HeapService.delete).base (evalEntry + 3913) t ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s16 : UserSpan p.readable (head + 24#64 + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable (head + 24#64) 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 24#64 + 16#64) 8 :=
    ((show DisjointRead vec 24 (head + 24#64) 24 from apart.reads).storeField 8 8
      (by decide)).field 16 8 (by decide)
  obtain ⟨total, -, h24, -, many, -⟩ := two_operands at_ small
  obtain ⟨some, -, -⟩ := end_differs at_ (by omega : count ≤ 8000511)
  have differ : (out + word (24 * (count + 2)) == out) = false :=
    Counts.differ out (by omega) (by omega)
  have none' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  rw [total] at last
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) (head + 24#64)) :=
    storeLE_changes
  refine enterSlice dropPart dropCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, many,
    differ, h24, begin_, Bool.false_eq_true, ↓reduceIte] 82
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [none', Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    have sum : head + 24#64 + 16#64 = head + 40#64 := by rw [BitVec.add_assoc]; rfl
    have h8 : out + (word (24 * (count + 2)) + 18446744073709551608#64) = head + 40#64 := by
      rw [← BitVec.add_assoc, ← total]
      bv_omega
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    rw [sum] at gap stop_ s16
    x86_steps 1 code ex room [top, h8, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Both ends of the stack are read again after the release. -/
theorem twoDropBetween (linked : Linked p m) (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (from_ : head = out + word (24 * count)) (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 3913, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3929 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 1 → i ≠ 2 → t.regs i = r i) ∧
      t.regs 2 = head + 24#64 ∧ t.regs 1 = out ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, -, -⟩ := end_differs from_ small
  have none' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice dropPart dropCode 75 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex linked [at_, first, last, none', Bool.false_eq_true, ↓reduceIte] 82
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n1 n2 => by simp [put_apply, n1, n2], rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
