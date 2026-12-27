import BtcLean.Impl.ISA.X86.BooleanTest
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_IF and OP_NOTIF on x86-64

  Both opcodes share one handler. In a branch that runs it tests the top
  element, removes it and notes the position of a false conditional. In every
  branch it counts the new conditional.

  Checked claims:
  * The machine steps around the test, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def ifRaw := isa_region coreAMD64EvalScript 3754 84
private def takenRaw := isa_region coreAMD64EvalScript 8402 24
private def closeRaw := isa_region coreAMD64EvalScript 9131 49
private def emptyRaw := isa_region coreAMD64EvalScript 20722 44
private def outerRaw := isa_region coreAMD64EvalScript 8248 9

private def ifCode := ifRaw.val
private def takenCode := takenRaw.val
private def closeCode := closeRaw.val
private def noneCode := emptyRaw.val
private def outerCode := outerRaw.val

private def ifPart : Slice := ⟨3754, ifCode, _, by decide +kernel, ifRaw.property⟩
private def takenPart : Slice := ⟨8402, takenCode, _, by decide +kernel, takenRaw.property⟩
private def closePart : Slice := ⟨9131, closeCode, _, by decide +kernel, closeRaw.property⟩
private def nonePart : Slice := ⟨20722, noneCode, _, by decide +kernel, emptyRaw.property⟩
private def outerPart : Slice := ⟨8248, outerCode, _, by decide +kernel, outerRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out stop : Word}
  {r : Nat → Word} {f : Flags} {count n : Nat}

/-- The handler reads both ends of the stack. It goes on with the test in a
branch that runs, and else with the count. -/
theorem ifEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 3754, r, f, m, fs⟩ (fun t =>
      t.pc = (if noneClosed (readLE m (sp + 112#64) 4) then evalEntry + 8248
        else evalEntry + 3781) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 3 → t.regs j = r j) ∧ t.regs 0 = out ∧ t.regs 3 = stop ∧
      t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  refine enterSlice ifPart ifCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last] 27
  refine ⟨?_, _, .refl, ?_, rfl, fun j n0 n3 => by simp [put_apply, n0, n3], rfl, rfl, rfl⟩ <;>
    (dsimp only [noneClosed]; split <;> decide)

/-- The new conditional is counted, and so are the elements of the stack. -/
theorem ifCounted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24)
    (first : readLE (storeLE 4 m (sp + 96#64) (word (n + 1))) vec 8 = out)
    (ended : r 3 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (depth : readLE m (sp + 96#64) 4 = word n) :
    CheckedArrives p ⟨evalEntry + 3781, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = storeLE 4 m (sp + 96#64) (word (n + 1))) := by
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have headers := headerCount (out := out) small
  have slot := room.store 96#64 4 (by decide)
  refine enterSlice ifPart ifCode 27 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, depth]
  refine ⟨⟨room.load _ 4 (by decide), slot⟩, (store_next code ex slot fun code => ?_).2⟩
  rw [show word n + 1#64 = word (n + 1) from Counts.add n 1] at code ⊢
  x86_steps 1 code ex room [top, frame, first, ended, alt, altEnd, headers]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- An empty stack fails in a branch that runs. -/
theorem ifNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (same : r 3 = r 0)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 8248, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 19)) := by
  have whole := linked
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice outerPart outerCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [same, beq_self_eq_true, ↓reduceIte]
  refine enterSlice nonePart noneCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- After a true element the end of the stack is read again. -/
theorem ifTaken (linked : Linked p m) (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 8417, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3781 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 3 → t.regs j = r j) ∧
      t.regs 3 = stop ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  refine enterSlice takenPart takenCode 15 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex linked [at_, last]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j n3 => by simp [put_apply, n3], rfl, rfl⟩

/-- After a false element the handler also notes the position of the new
conditional. -/
theorem ifClosed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24)
    (last : readLE (storeLE 4 m (sp + 112#64) (word n)) (vec + 8#64) 8 = stop)
    (depth : readLE m (sp + 96#64) 4 = word n) (small : n < 2 ^ 32) :
    CheckedArrives p ⟨evalEntry + 9152, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 3781 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 3 → t.regs j = r j) ∧
      t.regs 3 = stop ∧ t.mem = storeLE 4 m (sp + 112#64) (word n)) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  refine enterSlice closePart closeCode 21 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, depth, last, Counts.low small]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j n0 n3 => by simp [put_apply, n0, n3], rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
