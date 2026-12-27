import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_TOALTSTACK on x86-64

  The handler copies the top element of the main stack to the end of the
  alternative stack. If there is room it builds the copy in place, and else
  it calls the growing insertion. Then it goes to the code that removes the
  top element of the main stack.

  Checked claims:
  * An empty stack gives the status 17.
  * The machine steps between the calls.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 4261 219
private def growRaw := isa_region coreAMD64EvalScript 8437 33
private def byteRaw := isa_region coreAMD64EvalScript 9915 16
private def emptyRaw := isa_region coreAMD64EvalScript 10816 44

private def mainCode := mainRaw.val
private def growCode := growRaw.val
private def byteCode := byteRaw.val
private def noneCode := emptyRaw.val

private def mainPart : Slice := ⟨4261, mainCode, _, by decide +kernel, mainRaw.property⟩
private def growPart : Slice := ⟨8437, growCode, _, by decide +kernel, growRaw.property⟩
private def bytePart : Slice := ⟨9915, byteCode, _, by decide +kernel, byteRaw.property⟩
private def nonePart : Slice := ⟨10816, noneCode, _, by decide +kernel, emptyRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head place stop a b : Word}
  {r : Nat → Word} {f : Flags} {count n : Nat}

/-- OP_TOALTSTACK fails on an empty stack. -/
theorem toAltNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 4261, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
  refine enterSlice nonePart noneCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The registers that the handler has changed when it knows both places. -/
def toAltRegs : List Nat := [0, 1, 2, 3, 13]

/-- The handler finds the top element and the end of the alternative stack. -/
theorem toAltEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) (altEnd : readLE m (sp + 328#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 4261, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4311 ∧ t.fsBase = fs ∧ (∀ j ∉ toAltRegs, t.regs j = r j) ∧
      t.regs 3 = place ∧ t.regs 13 = head ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have some' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, vecAt, first, last, some', other, altEnd, end_cancels,
    Bool.false_eq_true, ↓reduceIte] 50
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
    simp only [toAltRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [put_apply, other], rfl, rfl, rfl⟩

/-- Without room the insertion is called. -/
theorem toAltFull (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (from_ : r 13 = head)
    (full : readLE m (sp + 336#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 4311, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m growEntry (evalEntry + 8465) t ∧ t.regs 7 = sp + 320#64 ∧
      t.regs 6 = place ∧ t.regs 2 = head) := by
  have whole := linked
  refine enterSlice mainPart mainCode 50 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, at_, full, beq_self_eq_true, ↓reduceIte]
  refine enterSlice growPart growCode 10 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, at_, from_]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- After the insertion the handler goes on with the main stack. -/
theorem toAltGrown (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 8465, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4452 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  refine enterSlice growPart growCode 28 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The main stack is not empty, so its top element is removed next. -/
theorem toAltRemove (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 4452, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3929 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧
      t.regs 1 = out ∧ t.regs 2 = head + 24#64 ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  refine enterSlice mainPart mainCode 191 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, some, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j n0 n1 n2 => by simp [put_apply, n0, n1, n2], rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
